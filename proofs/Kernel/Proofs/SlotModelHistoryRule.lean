import Lean
import Kernel.Proofs.SlotModelRejection
import Kernel.Proofs.SlotModelRetry
import Kernel.Proofs.RegistryPCSpan
import Kernel.Proofs.FsRunEdges
import Kernel.Proofs.RegistryPC

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.History
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.Schedule
open Direct.LoaderBoundary (AvoidCert Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Site (pc : Addr) (op : Form) : Prop extends Registry.PC.Site SlotModel.Site pc op where
  mxcsr : ∀ s, (op.book s).MXCSR = s.MXCSR

theorem stamp (pc : Addr) (op : Form) (site : SlotModel.Site pc op)
    (ok : (pc == 0x202310) = false)
    (mx : ∀ s, (op.book s).MXCSR = s.MXCSR) : Site pc op :=
  ⟨Registry.PC.stamp _ pc op site ok,mx⟩

theorem sameMx (s : X86.State Unit) : s.MXCSR = s.MXCSR := rfl

def Protected (p : Addr) := SlotModel.LoaderBoundary.Protected p ∨ Registry.fileBytes p

theorem protectedInput (p : Addr) (h : Protected p) : Inputs p := by
  rcases h with orig | files
  · exact SysTransition.protectedInput p orig
  have := Registry.file_bounds files
  exact Workspace.input (.inl (by omega))

namespace LoaderBoundary
theorem protectedConst {a : Addr} {n : Nat} {v : BitVec n}
    (mac : Separate a (n/8) 0x62a9c6 6) (flag : Separate a (n/8) 0x62a9d8 4)
    (check : decide (0x222ae0 ≤ a.toNat ∧ a.toNat + n/8 ≤ 0x1a00000) = true) :
    Avoids Protected (Write.store a v).journal := by
  have h := SlotModel.LoaderBoundary.protectedConst (v := v) mac flag check
  refine ⟨h.1,?_⟩
  rintro p b mem (orig | files)
  · exact h.2 p b mem orig
  obtain ⟨lo,hi⟩ := of_decide_eq_true check
  obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff a p v b).mp mem
  have upper := (Registry.file_bounds files).2
  rw [addr_sum _ _ (by omega)] at upper
  omega

theorem protectedSavedRsp (v : Addr) : Avoids Protected (Write.store 0x62a980 v).journal :=
  protectedConst (by decide) (by decide) (by decide)

theorem protectedFrameWord {k : Nat} (i : Fin 16) (hk : k < 22) (v : Addr) :
    Avoids Protected (Write.store (cell (procTF i) k) v).journal := by
  have base := procTF_nat i
  have low : (cell (procTF i) k).toNat = (procTF i).toNat + 8*k :=
    addr_sum _ _ (by omega)
  have h := SlotModel.LoaderBoundary.protectedFrameWord i hk v
  refine ⟨h.1,?_⟩
  rintro p b mem (orig | files)
  · exact h.2 p b mem orig
  obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff _ p v b).mp mem
  rcases files with ⟨u,fd⟩ | tables
  · unfold Window at fd
    rw [addr_sum _ _ (by omega)] at fd
    by_cases lt : u.val < i.val <;> omega
  · rw [addr_sum _ _ (by omega)] at tables
    omega
end LoaderBoundary

namespace Safe
abbrev Proof := AvoidCert Protected Site

def Route (src dst nr : Addr) (cost : Nat) : Prop :=
  ∀ ⦃x : View⦄, x.pc = src → x.regs[8] = nr →
    Proof cost x (fun y => y.pc = dst ∧ y.regs = x.regs ∧ y.ram = x.ram)

def TailCall (pc dst : Addr) : Prop :=
  ∀ ⦃x : View⦄, x.pc = pc → Inside Inputs x.sp 8 →
    Proof 2 x (fun y => y.pc = dst ∧ y.regs = popped x ∧ y.ram = x.ram ∧ y.flags = x.flags)

theorem pushLog {i : Fin 16} {x : View} {ret : Addr} (h : Caller i ret x) (v : Addr) :
    Avoids Protected (Write.store (x.regs[4]-8) v).journal := by
  apply (RetrySafe.pushLog h v).mono
  rintro p (orig | files)
  · exact .inl orig
  have := Registry.file_bounds files
  exact .inr (by unfold inBSS; omega)
end Safe

open Lean Elab Command

private def dstName (n : Name) : Name :=
  if (`Kernel.Proofs.Direct.SlotModel.LoaderBoundary).isPrefixOf n then
    n.replacePrefix `Kernel.Proofs.Direct.SlotModel.LoaderBoundary
      `Kernel.Proofs.Direct.SlotModel.SysTransition.History.LoaderBoundary
  else if (`Kernel.Proofs.Direct.SlotModel.SysTransition.Safe).isPrefixOf n then
    n.replacePrefix `Kernel.Proofs.Direct.SlotModel.SysTransition.Safe
      `Kernel.Proofs.Direct.SlotModel.SysTransition.History.Safe
  else n

private def annotated (env : Environment) (n : Name) (us : List Level) : Option Expr := do
  if n == ``SlotModel.Site then return mkConst ``Site
  if n == ``SlotModel.LoaderBoundary.Protected then return mkConst ``Protected
  let dest := dstName n
  if n != dest && env.contains dest then return .const dest us
  let some (.thmInfo d) := env.find? n | none
  let .app (.app (.const s _) pc) op := d.type | none
  guard (s == ``SlotModel.Site)
  let ok := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.false)
  return mkApp5 (mkConst ``stamp) pc op (.const n us) ok (mkConst ``sameMx)

private def audit (env : Environment) (e : Expr) : Expr :=
  e.replace fun t => match t with
    | .const n us => annotated env n us
    | _ => none

elab "slot_history " id:ident : command => do
  let env ← getEnv
  let root := if (`LoaderBoundary).isPrefixOf id.getId then `Kernel.Proofs.Direct.SlotModel
    else `Kernel.Proofs.Direct.SlotModel.SysTransition
  let src := root ++ id.getId
  let name := dstName src
  let some (.thmInfo d) := env.find? src | throwError "Expected a theorem at {src}"
  let type := audit env d.type
  let value := audit env d.value
  liftCoreM (addDecl (.thmDecl { name, type, value, levelParams := d.levelParams }))

end Kernel.Proofs.Direct.SlotModel.SysTransition.History
