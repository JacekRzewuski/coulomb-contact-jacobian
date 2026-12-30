import ContactJacobian
import Lean.Util.CollectAxioms

/-! Emit the theorem declarations reached from the principal claims. This is
a dependency inventory. The separate Audit.lean covers the entire package. -/

open Lean in
run_cmd do
  let env ← getEnv
  let claims := #[
    ``Photon.Contact.Impulse.disk_hasFDerivAt,
    ``Photon.Contact.Impulse.disk_differentiable_iff,
    ``Photon.Contact.Impulse.selectedD_inactive,
    ``Photon.Contact.Impulse.selectedD_rim,
    ``Photon.Contact.Frozen.residual_hasFDerivAt,
    ``Photon.Contact.Frozen.selectedJacobian_single,
    ``Photon.Contact.Frozen.selectedJacobian_scale,
    ``Photon.Contact.Frozen.coupled_pressure,
    ``Photon.Contact.Frozen.coupled_switches,
    ``Photon.Contact.Frozen.SwitchWitness.derivative_at_local_switch]
  let (_, deps) := ((claims.forM CollectAxioms.collect).run env).run {}
  let mut lines := #[]
  for name in deps.visited do
    let some info := env.find? name | throwError m!"Missing declaration {name}"
    if info.isTheorem then
      let some i := env.getModuleIdxFor? name | throwError m!"Missing module for {name}"
      lines := lines.push s!"{env.header.moduleNames[i]!}\t{name}"
  if lines.isEmpty then throwError "Empty proof inventory"
  IO.println "module\ttheorem"
  for line in lines.qsort (· < ·) do
    IO.println line
