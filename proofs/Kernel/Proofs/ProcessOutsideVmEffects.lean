import Kernel.Proofs.ProcessOutsideVmEntry
import Kernel.Proofs.ProcessOutsideVmBody

variable [Kernel.Proofs.NetworkConfig]

open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct
open Kernel.Proofs.Direct.Assembly.Slice (CheckedTick StrongTick)
open Kernel.Proofs.Direct.SlotModel.SysTransition (GuardBytes)
open Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm (MapEdge VmLog)
open Kernel.Proofs.Direct.NetRun.DenialVisit (VisitInvariant)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept)
open Kernel.Proofs.Direct.ProcessOutside (WithMetadata)
open Kernel.Proofs.Direct.ProcessOutside.VmProof (frame original reload Effects)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

namespace Kernel.Proofs.OutsideVM.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {model b : PlatformState}
  {s : Fin 16} {t : Nat} {a d : PlatformState} {o : StepObs}

theorem PBrkTick.narrow (h : PBrkTick w e sig t a d o) :
    WithMetadata (_root_.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PBrkTick w e sig) t a d o := by
  rcases h with h | h
  · exact ⟨.inl (reload h).1,(reload h).2⟩
  · exact ⟨.inr (original (P := HistKept) h),frame (P := HistKept) h⟩

theorem PGrowTick.narrow (h : PGrowTick w e sig model s t a d o) :
    WithMetadata (_root_.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PGrowTick w e sig model s) t a d o := by
  rcases h with h | h | ⟨va,h⟩
  · exact ⟨.inl (original h),frame h⟩
  · exact ⟨.inr (.inl (original (P := HistKept) h)),frame (P := HistKept) h⟩
  · exact ⟨.inr (.inr ⟨va,h.1⟩),h.2⟩

theorem PMmapTick.narrow (h : PMmapTick w e sig model s t a d o) :
    WithMetadata (_root_.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PMmapTick w e sig model s) t a d o := by
  rcases h with h | h | ⟨va,h⟩ | ⟨i,m,h⟩
  · exact ⟨.inl (reload h).1,(reload h).2⟩
  · exact ⟨.inr (.inl (original (P := HistKept) h)),frame (P := HistKept) h⟩
  · exact ⟨.inr (.inr (.inl ⟨va,h.1⟩)),h.2⟩
  · exact ⟨.inr (.inr (.inr ⟨i,m,h.1⟩)),h.2⟩

theorem PBrkTick.checked (hw : valid w) (h : PBrkTick w e sig t a d o) :
    StrongTick w e sig model t a d o ∧ RunService.GuardedCpu w e sig t a d o :=
  _root_.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PBrkTick.checked hw (PBrkTick.narrow h).1

theorem PBrkTick.visitEffects {k : Nat} (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (h : PBrkTick w e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k)) :
    Effects VisitInvariant w e sig b k :=
  ⟨_root_.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PBrkTick.visitEffects hb edge
    (PBrkTick.narrow h).1,(PBrkTick.narrow h).2⟩

theorem PBrkTick.vm (h : PBrkTick w e sig t a d o) : VmLog w e sig model t a d o :=
  _root_.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PBrkTick.vm (PBrkTick.narrow h).1

theorem PGrowTick.keep (hw : valid w) (h : PGrowTick w e sig model s t a d o) :
    Frame GuardBytes a.cpu.external d.cpu.external ∧ d.cpu.CR3 = a.cpu.CR3 ∧ d.cpu.CPL = 0 :=
  _root_.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PGrowTick.keep hw (PGrowTick.narrow h).1

theorem PGrowTick.checked (hw : valid w) (h : PGrowTick w e sig model s t a d o) :
    StrongTick w e sig model t a d o ∧ RunService.GuardedCpu w e sig t a d o :=
  _root_.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PGrowTick.checked hw (PGrowTick.narrow h).1

theorem PGrowTick.visitEffects {k : Nat} (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (h : PGrowTick w e sig b s k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (zero : s = 0 → ∃ j nr, Transport.request FsRun.lm pin (traceWith e sig b) j k nr) :
    Effects VisitInvariant w e sig b k :=
  ⟨_root_.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PGrowTick.visitEffects hb edge
    (PGrowTick.narrow h).1 zero,(PGrowTick.narrow h).2⟩

theorem PGrowAll.edge (hw : valid w) (edge : Edge e sig t a d o) (h : PGrowAll w e sig model s t a d o) :
    MapEdge w e sig t a d o :=
  _root_.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PGrowAll.edge (model := model) (s := s) hw edge
    (Or.imp_right (fun step => (PGrowTick.narrow step).1) h)

theorem PGrowAll.checked (h : PGrowAll w e sig model s t a d o) : CheckedTick w e sig model t a d o :=
  _root_.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PGrowAll.checked (s := s)
    (Or.imp_right (fun step => (PGrowTick.narrow step).1) h)

theorem PMmapTick.keep (hw : valid w) (h : PMmapTick w e sig model s t a d o) :
    Frame GuardBytes a.cpu.external d.cpu.external ∧ d.cpu.CR3 = a.cpu.CR3 ∧ d.cpu.CPL = 0 :=
  _root_.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PMmapTick.keep hw (PMmapTick.narrow h).1

theorem PMmapTick.checked (hw : valid w) (h : PMmapTick w e sig model s t a d o) :
    StrongTick w e sig model t a d o ∧ RunService.GuardedCpu w e sig t a d o :=
  _root_.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PMmapTick.checked hw (PMmapTick.narrow h).1

theorem PMmapTick.visitEffects {k : Nat} (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (h : PMmapTick w e sig b s k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (zero : s = 0 → ∃ j nr, Transport.request FsRun.lm pin (traceWith e sig b) j k nr) :
    Effects VisitInvariant w e sig b k :=
  ⟨_root_.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PMmapTick.visitEffects hb edge
    (PMmapTick.narrow h).1 zero,(PMmapTick.narrow h).2⟩

theorem PMmapAll.edge (hw : valid w) (edge : Edge e sig t a d o) (h : PMmapAll w e sig model s t a d o) :
    MapEdge w e sig t a d o :=
  _root_.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PMmapAll.edge (model := model) (s := s) hw edge
    (Or.imp_right (fun step => (PMmapTick.narrow step).1) h)

theorem PMmapAll.checked (h : PMmapAll w e sig model s t a d o) : CheckedTick w e sig model t a d o :=
  _root_.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm.PMmapAll.checked (s := s)
    (Or.imp_right (fun step => (PMmapTick.narrow step).1) h)

end Kernel.Proofs.OutsideVM.Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
