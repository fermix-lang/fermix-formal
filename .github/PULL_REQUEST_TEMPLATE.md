<details>
<summary>简体中文</summary>

### 变更摘要
- 说明本 PR 涉及的形式化命题、证明或治理改动。

### 联动校验
- [ ] 本地运行 `python3 scripts/check_no_secrets.py --tree` 通过
- [ ] 本地运行 `python3 scripts/verify_ssot.py` 通过
- [ ] 核心模块零 `sorry` / `admit` / `native_decide` / 自定义 `axiom`
- [ ] 已同步更新 `SpecCheck.lean`、`AuditAxioms.lean`、`comparator.json` 与 `formalization.yaml`（如涉及新增定理或模块）

---

</details>

## Summary

- Describe what formal statements, proofs, or governance gates changed and why.

## Verification

- [ ] `python3 scripts/check_no_secrets.py --tree`
- [ ] `python3 scripts/verify_ssot.py`
- [ ] `lake build -KwarningAsError=true FermixFormalCore Solution SpecCheck`
- [ ] `python3 scripts/check_axioms.py AuditAxioms.lean propext,Quot.sound,Classical.choice`
