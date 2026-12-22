import Kernel.Proofs.SlotModelDispatchAll

namespace Kernel.Proofs.Direct.CopyGuard.Dispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct.LoaderBoundary (AvoidCert Avoids)
open SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def Protected (p : Addr) : Prop :=
  SlotModel.LoaderBoundary.Protected p ∨ p.toNat < 0x1220000 ∨ 0x1240000 ≤ p.toNat

theorem pushLog {i : Fin 16} {x : View} {ret : Addr} (h : Caller i ret x) (v : Addr) :
    Avoids Protected (Write.store (x.regs[4]-8) v).journal := by
  have log := Safe.pushLog h v
  refine ⟨log.1,?_⟩
  rintro p b mem (g|off)
  · exact log.2 p b mem g
  obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff _ _ v b).mp mem
  have lo := h.lo
  have hi := h.hi
  rw [addr_sum _ _ (by rw [h.sp]; omega),h.sp] at off
  omega

structure BodySite (pc : Addr) (op : Form) : Prop where
  site : SlotModel.Site pc op
  skip : (pc == 0x202310 || pc == 0x208280 || pc == 0x205b90 ||
    pc == 0x205970 || pc == 0x205db0) = false
  mx : ∀ s, (op.book s).MXCSR = s.MXCSR

theorem sameMx (s : X86.State Unit) : s.MXCSR = s.MXCSR := rfl

abbrev Proof := AvoidCert Protected BodySite

def Route (src dst nr : Addr) (cost : Nat) : Prop :=
  ∀ ⦃x : View⦄, x.pc = src → x.regs[8] = nr →
    Proof cost x (fun y => y.pc = dst ∧ y.regs = x.regs ∧ y.ram = x.ram)

def TailCall (pc dst : Addr) : Prop :=
  ∀ ⦃x : View⦄, x.pc = pc → Inside Inputs x.sp 8 →
    Proof 2 x (fun y => y.pc = dst ∧ y.regs = popped x ∧ y.ram = x.ram ∧ y.flags = x.flags)

open Lean Elab Command

private def source := `Kernel.Proofs.Direct.SlotModel.SysTransition.Safe
private def dest := `Kernel.Proofs.Direct.CopyGuard.Dispatch

private def translate (env : Environment) (e : Expr) : Expr :=
  e.replace fun t => match t with
    | .const n us => do
      if n == ``SlotModel.Site then return mkConst ``BodySite
      if n == ``SlotModel.LoaderBoundary.Protected then return mkConst ``Protected
      if source.isPrefixOf n then
        let dst := n.replacePrefix source dest
        if env.contains dst then return .const dst us
      let some (.thmInfo d) := env.find? n | none
      let .app (.app (.const s _) pc) op := d.type | none
      guard (s == ``SlotModel.Site)
      let ok := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.false)
      return mkApp5 (mkConst ``BodySite.mk) pc op (.const n us) ok (mkConst ``sameMx)
    | _ => none

elab "copy_dispatch " id:ident : command => do
  let env ← getEnv
  let src := source ++ id.getId
  let name := dest ++ id.getId
  let some (.thmInfo d) := env.find? src | throwError "Expected a theorem at {src}"
  let type := translate env d.type
  let value := translate env d.value
  liftCoreM (addDecl (.thmDecl { name, type, value, levelParams := d.levelParams }))

end Kernel.Proofs.Direct.CopyGuard.Dispatch
