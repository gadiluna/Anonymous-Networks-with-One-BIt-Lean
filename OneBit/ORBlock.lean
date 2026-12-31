import OneBit.Flood

/-! Reusable physical implementation of a synchronous distributed OR call. -/
namespace OneBit.ORBlock

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The receiver is given the number of neighbors that broadcast one. -/
noncomputable def ones (G : SimpleGraph V) (bits : V → Bool) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun u => G.Adj u v ∧ bits u = true)).card

/-- The receive transition uses just the old local bit and this count. -/
def receive (own : Bool) (oneCount : ℕ) : Bool := own || decide (0 < oneCount)

omit [DecidableEq V] in
/-- Flood's graph semantics is implementable with the anonymous counting
interface: the update needs no neighbor identities or incoming edge names. -/
theorem boolStep_eq_receive (G : SimpleGraph V) (bits : V → Bool) (v : V) :
    Flood.boolStep G bits v = receive (bits v) (ones G bits v) := by
  classical
  simp [Flood.boolStep, receive, ones, Finset.card_pos, Finset.Nonempty]

/-- Every round broadcasts the sender's single stored bit and processes the
anonymous count at each receiver. -/
noncomputable def messageRun (G : ℕ → SimpleGraph V) (bits : V → Bool) : ℕ → V → Bool
  | 0 => bits
  | t + 1 => fun v => receive (messageRun G bits t v) (ones (G t) (messageRun G bits t) v)

omit [DecidableEq V] in
theorem messageRun_eq_boolRun (G : ℕ → SimpleGraph V) (bits : V → Bool) (t : ℕ) :
    messageRun G bits t = Flood.boolRun G bits t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      funext v
      simp only [messageRun, ih, Flood.boolRun, boolStep_eq_receive]

/-- The full local Boolean vector after exactly U−1 actual message rounds,
starting at an arbitrary offset of the changing graph schedule. -/
noncomputable def response (G : ℕ → SimpleGraph V) (U start : ℕ) (bits : V → Bool) : V → Bool :=
  Flood.boolRun (fun t => G (start + t)) bits (U - 1)

omit [DecidableEq V] in
theorem response_eq_messageRun (G : ℕ → SimpleGraph V) (U start : ℕ) (bits : V → Bool) :
    response G U start bits = messageRun (fun t => G (start + t)) bits (U - 1) := by
  rw [messageRun_eq_boolRun]
  rfl

/-- Mathematical specification of the common returned Boolean. It is used
only in proofs; response above executes the physical send/receive algorithm. -/
noncomputable def answer (bits : V → Bool) : Bool := by
  classical
  exact decide (∃ v, bits v = true)

theorem response_eq_answer (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U start : ℕ) (hU : Fintype.card V ≤ U) (bits : V → Bool) (v : V) :
    response G U start bits v = answer bits := by
  classical
  have h := Flood.boolean_upper_bound_computes_or
    (fun t => G (start + t)) (fun t => hG (start + t)) bits U hU v
  have hs : response G U start bits v = true ↔ answer bits = true := by
    simpa [response, answer] using h
  cases hr : response G U start bits v <;> cases ha : answer bits <;> simp_all

theorem responses_synchronized (G : ℕ → SimpleGraph V) (hG : ∀ t, (G t).Connected)
    (U start : ℕ) (hU : Fintype.card V ≤ U) (bits : V → Bool) (v w : V) :
    response G U start bits v = response G U start bits w := by
  rw [response_eq_answer G hG U start hU, response_eq_answer G hG U start hU]

/-- The instrumented Flood semantics records exactly the block duration. -/
theorem exact_rounds (G : ℕ → SimpleGraph V) (U start : ℕ) (bits : V → Bool) :
    (Flood.runWithCost (fun t => G (start + t)) (Flood.initialSet bits) (U - 1)).2 = U - 1 :=
  Flood.exactly_k_rounds _ _ _

end OneBit.ORBlock
