import Kernel.Proofs.SlotModelDispatchAll
import Kernel.Proofs.SlotModelTrapGuard

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.Schedule
open Direct.LoaderBoundary (AvoidCert Avoids)
set_option autoImplicit false
set_option maxHeartbeats 350000

def RetryBytes (p : Addr) : Prop := SlotModel.LoaderBoundary.Protected p ∨ inBSS p

theorem RetryBytes.input {p : Addr} (hp : RetryBytes p) : Inputs p := by
  rcases hp with h | h
  · exact protectedInput p h
  unfold inBSS at h
  exact Workspace.input (.inl (by omega))

theorem RetryBytes.tf (i : Fin 16) {p : Addr} (hp : Window (procTF i).toNat 176 p) :
    RetryBytes p := by
  right
  unfold Window at hp
  rw [procTF_nat] at hp
  unfold inBSS
  omega

namespace RetrySafe
abbrev Proof := AvoidCert RetryBytes SlotModel.Site

def Route (src dst nr : Addr) (cost : Nat) : Prop :=
  ∀ ⦃x : View⦄, x.pc = src → x.regs[8] = nr →
    Proof cost x (fun y => y.pc = dst ∧ y.regs = x.regs ∧ y.ram = x.ram)

def TailCall (pc dst : Addr) : Prop :=
  ∀ ⦃x : View⦄, x.pc = pc → Inside Inputs x.sp 8 →
    Proof 2 x (fun y => y.pc = dst ∧ y.regs = popped x ∧ y.ram = x.ram ∧ y.flags = x.flags)

theorem pushLog {i : Fin 16} {x : View} {ret : Addr} (h : Caller i ret x) (v : Addr) :
    Avoids RetryBytes (Write.store (x.regs[4]-8) v).journal := by
  have log := Safe.pushLog h v
  refine ⟨log.1,?_⟩
  rintro p b mem (g|bss)
  · exact log.2 p b mem g
  obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff _ _ v b).mp mem
  have lo := h.lo
  have hi := h.hi
  unfold inBSS at bss
  rw [addr_sum _ _ (by rw [h.sp]; omega),h.sp] at bss
  omega

open Lean Elab Command
private def beforeName := `Kernel.Proofs.Direct.SlotModel.SysTransition.Safe
private def afterName := `Kernel.Proofs.Direct.SlotModel.SysTransition.RetrySafe

private def protectRetry (env : Environment) (e : Expr) : Expr :=
  e.replace fun t =>
    match t with
    | .const n us =>
      if n == ``SlotModel.LoaderBoundary.Protected then some (mkConst ``RetryBytes)
      else if beforeName.isPrefixOf n then
        let name := n.replacePrefix beforeName afterName
        if env.contains name then some (.const name us) else none
      else none
    | _ => none

elab "retry_check " id:ident : command => do
  let env ← getEnv
  let src := beforeName ++ id.getId
  let dst := afterName ++ id.getId
  let some (.thmInfo d) := env.find? src | throwError "Expected a theorem at {src}"
  let type := protectRetry env d.type
  let value := protectRetry env d.value
  liftCoreM (addDecl (.thmDecl { name := dst, type, value, levelParams := d.levelParams }))

end RetrySafe
end Kernel.Proofs.Direct.SlotModel.SysTransition
