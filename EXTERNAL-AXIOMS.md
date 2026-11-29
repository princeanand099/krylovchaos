# External Axioms

`KrylovChaos` introduces no custom axioms. Every declaration depends only on Lean 4's standard axioms:

- `propext`
- `Classical.choice`
- `Quot.sound`

Verify locally with:

```bash
lake env lean KrylovChaos/AuditAxioms.lean
lake comparator
```
