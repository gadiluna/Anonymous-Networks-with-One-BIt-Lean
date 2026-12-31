CXX ?= c++
CXXFLAGS ?= -O3 -std=c++17 -Wall -Wextra -Wpedantic
CPPFLAGS ?=
LDLIBS ?= -lgmpxx -lgmp

all: onebit_sim

onebit_sim: onebit_sim.cpp exact_basis.hpp
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) onebit_sim.cpp -o $@ $(LDFLAGS) $(LDLIBS)

test_basis: tests/test_basis.cpp exact_basis.hpp
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) tests/test_basis.cpp -o $@ $(LDFLAGS) $(LDLIBS)

test: onebit_sim test_basis
	./test_basis
	python3 tests/test_simulator.py --binary ./onebit_sim

clean:
	rm -f onebit_sim test_basis

.PHONY: all test clean
