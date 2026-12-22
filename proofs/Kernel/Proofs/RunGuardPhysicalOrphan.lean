import Kernel.Proofs.AssemblyLeafRule
import Kernel.Proofs.RunGuardAnswerOrphanPlan
import Kernel.Proofs.RunGuardPhysicalScanPlan

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan.Physical
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
open Kernel.Proofs.Direct.LoaderBoundary (Avoids AvoidCert)
open Kernel.Proofs.Direct.RunGuardCold.ScanLog (Mark)
open Kernel.Proofs.Direct.NetRun (BudgetBytes)
open Kernel.Proofs.Direct.NetRun.DenialVisit (PassiveBytes)
open Kernel.Proofs.Direct.SlotModel.NanoTime.Sys (clockBytes)
open Kernel.Proofs.Registry.PC.Avoid (OtherSite)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

inductive Code : Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → Code 0 x Q
  | issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      OtherSite pc op → x.pc = pc → op.guard x →
      (∀ q, Log.Allowed (op.eval x q).write) →
      (∀ q, Code n ((op.eval x q).apply x) Q) → Code (n+1) x Q

leaf_replay Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan.Log keeping
    Kernel.Proofs.Registry.PC.Journal.kept for
  Code.atPc Code.bind Code.weaken Code.jcc Code.jump
  visit_test visit_parent visit_zombie visit_free visit_next visit_run scan_run
  finish_test finish_zombie finish_free finish_run entry_run orphanScan

def Fixed (p : Addr) : Prop :=
  Registry.fileBytes p ∨ Window 0x20d1f0 4 p ∨ Window 0x20d1f4 4 p ∨
    clockBytes p ∨ BudgetBytes p ∨ Window 0x62a9e0 2 p

theorem Fixed.input {p : Addr} (hp : Fixed p) : Inputs p := by
  rcases hp with f | current | rest
  · exact Registry.PC.Journal.kept_input (.inr f)
  · exact PassiveBytes.input (.inl (.inl current))
  exact PassiveBytes.input (.inr rest)

theorem avoidStore {n off : Nat} (t : Fin 16) (v : BitVec n)
    (low : 688 ≤ off) (high : off + n/8 ≤ 724) :
    Avoids Fixed (Write.store (fieldAddr t off) v).journal := by
  have addr := field_nat t (by omega : off ≤ 912)
  have files := Log.away t v low high
  refine ⟨files.1,?_⟩
  intro p byte mem hit
  rcases hit with f | rest
  · exact files.2 p byte mem f
  obtain ⟨j,lt,rfl,_⟩ := (BusMemory.entry_iff (fieldAddr t off) p v byte).mp mem
  unfold clockBytes BudgetBytes Window at rest
  rw [addr_sum _ _ (by omega)] at rest
  omega

theorem avoid {d : Write} (h : Log.Allowed d) : Avoids Fixed d.journal := by
  cases h with
  | quiet => exact .nil
  | _ => exact avoidStore _ _ (by decide) (by decide)

theorem Code.sites {n : Nat} {x : View} {Q : View → Prop} (h : Code n x Q) :
    AvoidCert Fixed Mark n x Q := by
  induction h with
  | done ok => exact .done ok
  | issue site ip guard safe _ ih =>
    exact .issue ⟨site.1,site.2⟩ ip guard (fun q => avoid (safe q)) ih

end Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan.Physical
