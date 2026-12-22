import Lean
import Kernel.Proofs.NetRunBudget
import Kernel.Proofs.SlotModelHistoryCut

namespace Kernel.Proofs.Direct.NetRun.Pid
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Direct.LoaderBoundary (AvoidCert Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def Checked (pc : Addr) (op : Form) : Prop :=
  History.Site pc op ∧ pc ≠ FsRun.lm.rxCopyEntryPc

theorem stamp (pc : Addr) (op : Form) (site : SlotModel.Site pc op)
    (ok : (pc == 0x202310) = false) (mx : ∀ s, (op.book s).MXCSR = s.MXCSR)
    (other : (pc == 0x205b90) = false) : Checked pc op := by
  refine ⟨History.stamp pc op site ok mx,?_⟩
  intro copy
  change pc = 0x205b90 at copy
  rw [copy] at other
  contradiction

def Protected (p : Addr) : Prop := History.Protected p ∨ BudgetBytes p

theorem protectedInput (p : Addr) (hp : Protected p) : Inputs p :=
  hp.elim (History.protectedInput p) BudgetBytes.input

namespace LoaderBoundary

theorem protectedConst {a : Addr} {n : Nat} {v : BitVec n}
    (mac : Separate a (n/8) 0x62a9c6 6) (flag : Separate a (n/8) 0x62a9d8 4)
    (check : decide (0x222ae0 ≤ a.toNat ∧ a.toNat + n/8 ≤ 0x1a00000) = true)
    (apart : decide (a.toNat + n/8 ≤ 0x62a988 ∨ 0x62a998 ≤ a.toNat) = true) :
    Avoids Protected (Write.store a v).journal := by
  have old := History.LoaderBoundary.protectedConst (v := v) mac flag check
  have away := of_decide_eq_true apart
  refine ⟨old.1,?_⟩
  rintro p u mem (orig|hit)
  · exact old.2 p u mem orig
  obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff a p v u).mp mem
  have := of_decide_eq_true check
  unfold BudgetBytes Window at hit
  rw [addr_sum _ _ (by omega)] at hit
  omega

theorem protectedSavedRsp (v : Addr) : Avoids Protected (Write.store 0x62a980 v).journal :=
  protectedConst (by decide) (by decide) (by decide) (by decide)

theorem protectedFrameWord {k : Nat} (i : Fin 16) (hk : k < 22) (v : Addr) :
    Avoids Protected (Write.store (cell (procTF i) k) v).journal := by
  have old := History.LoaderBoundary.protectedFrameWord i hk v
  refine ⟨old.1,?_⟩
  rintro p u mem (orig|hit)
  · exact old.2 p u mem orig
  have base := procTF_nat i
  have off : (cell (procTF i) k).toNat = (procTF i).toNat + 8*k :=
    addr_sum _ _ (by omega)
  obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff _ p v u).mp mem
  unfold BudgetBytes Window at hit
  rw [addr_sum _ _ (by omega)] at hit
  omega
end LoaderBoundary

namespace Safe
abbrev Proof := AvoidCert Protected Checked

def Route (src dst nr : Addr) (cost : Nat) : Prop :=
  ∀ ⦃x : View⦄, x.pc = src → x.regs[8] = nr →
    Proof cost x (fun y => y.pc = dst ∧ y.regs = x.regs ∧ y.ram = x.ram)

def TailCall (pc dst : Addr) : Prop :=
  ∀ ⦃x : View⦄, x.pc = pc → Inside Inputs x.sp 8 →
    Proof 2 x (fun y => y.pc = dst ∧ y.regs = popped x ∧ y.ram = x.ram ∧ y.flags = x.flags)

theorem pushLog {i : Fin 16} {x : View} {ret : Addr} (h : Caller i ret x) (v : Addr) :
    Avoids Protected (Write.store (x.regs[4]-8) v).journal := by
  have old := History.Safe.pushLog h v
  refine ⟨old.1,?_⟩
  rintro p u mem (orig|hit)
  · exact old.2 p u mem orig
  apply (RetrySafe.pushLog h v).2 p u mem
  exact .inr (by unfold BudgetBytes Window at hit; unfold inBSS; omega)
end Safe

open Lean Elab Command
private def source := `Kernel.Proofs.Direct.SlotModel.SysTransition.History
private def target := `Kernel.Proofs.Direct.NetRun.Pid

private def refineHistory (env : Environment) (expr : Expr) : Expr :=
  let check := fun val => mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) val
  let checked := expr.replace fun t =>
    if t.isAppOfArity ``History.stamp 5 then
      some (mkApp t (check (mkConst ``Bool.false)))
    else if t.isAppOfArity ``History.LoaderBoundary.protectedConst 6 then
      some (mkApp t (check (mkConst ``Bool.true)))
    else none
  checked.replace fun t =>
    match t with
    | .const n us =>
      if n == ``History.Site then some (mkConst ``Checked)
      else if source.isPrefixOf n then
        let dst := n.replacePrefix source target
        if env.contains dst then some (.const dst us) else none
      else none
    | _ => none

elab "net_pid_check " id:ident : command => do
  let env ← getEnv
  let src := source ++ id.getId
  let dst := target ++ id.getId
  let some (.thmInfo d) := env.find? src | throwError "Expected a theorem at {src}"
  let type := refineHistory env d.type
  let value := refineHistory env d.value
  liftCoreM (addDecl (.thmDecl { name := dst, type, value, levelParams := d.levelParams }))

end Kernel.Proofs.Direct.NetRun.Pid
