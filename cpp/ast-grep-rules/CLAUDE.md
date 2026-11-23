# cpp/ast-grep-rules

Declarative C++ tree-shape rules loaded by `aspergillus-cpp-gate`:
- `asp301-no-throw.yml`: forbids `throw` expressions in declared core paths.
- `asp303-no-catch-all.yml`: forbids `catch (...)` blanket handlers.
