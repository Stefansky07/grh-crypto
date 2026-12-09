"""Operation counters shared by all reference algorithms."""

from dataclasses import dataclass


@dataclass
class Counter:
    modular_exponentiations: int = 0
    symbol_evaluations: int = 0
    primality_tests: int = 0
    candidates: int = 0
    corrections: int = 0
    field_multiplications: int = 0

    def modpow(self) -> None:
        self.modular_exponentiations += 1

    def symbol(self) -> None:
        self.symbol_evaluations += 1

    def candidate(self) -> None:
        self.candidates += 1

    def as_dict(self) -> dict[str, int]:
        return {
            "modular_exponentiations": self.modular_exponentiations,
            "symbol_evaluations": self.symbol_evaluations,
            "primality_tests": self.primality_tests,
            "candidates": self.candidates,
        }
