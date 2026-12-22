import Kernel.Proofs.FamilyVmPhysEnd
import Kernel.Proofs.ProcessOutsideWaitReply
import Kernel.Proofs.UserCopyReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.VmProof
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Registry.PC
open Direct.LoaderBoundary (Avoids)
open Direct.ProcessRun (fieldAddr field_nat)
open NetRun.DenialVisit (Leaf Widen)
open SlotModel.UserAlloc.Vm (ReloadTick)
open RunGuardCold.Fresh (HistKept)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def Wide (P : Addr → Prop) := Widen (fun p => P p ∨ FsRun.Metadata p)

omit [Kernel.Proofs.NetworkConfig] in
theorem Wide.input {P : Addr → Prop} (base : ∀ q, P q → Inputs q) (q : Addr)
    (h : Wide P q) : Inputs q :=
  Widen.input (P := fun p => P p ∨ FsRun.Metadata p) (fun p hp => hp.elim (base p) (fun m => Keep.input p (.inr m))) q h

omit [Kernel.Proofs.NetworkConfig] in
private theorem store {a : Addr} {n : Nat} {v : BitVec n}
    (old : Avoids (Widen Journal.kept) (Write.store a v).journal)
    (hi : a.toNat + n/8 ≤ 2^64)
    (sep : (0x20d008 ≤ a.toNat ∧ a.toNat + n/8 ≤ 0x222ae0) ∨ 0x629300 ≤ a.toNat) :
    Avoids (Wide Journal.kept) (Write.store a v).journal := by
  have away : Avoids FsRun.Metadata (Write.store a v).journal := by
    refine .store old.1 ?_ hi
    intro p hp hit
    unfold Window at hp
    unfold FsRun.Metadata Window at hit
    omega
  refine ⟨old.1,?_⟩
  rintro p b mem ((h|h)|h)
  · exact old.2 p b mem (.inl h)
  · exact away.2 p b mem h
  · exact old.2 p b mem (.inr h)

omit [Kernel.Proofs.NetworkConfig] in
theorem above {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x1240000) :
    Avoids (Wide Journal.kept) (Write.store a v).journal :=
  store (PhysicalJournal.above lo hi) (by omega) (.inr (by omega))

omit [Kernel.Proofs.NetworkConfig] in
theorem brkAvoid (s : Fin 16) (v : Addr) :
    Avoids (Wide Journal.kept) (Write.store (fieldAddr s 0x2f0) v).journal := by
  have := field_nat s (off := 0x2f0) (by decide)
  have hs := s.isLt
  exact store (PhysicalJournal.brkAvoid s v) (by omega) (.inl (by omega))

omit [Kernel.Proofs.NetworkConfig] in
theorem countAvoidAny (s : Fin 16) (v : Addr) :
    Avoids (Wide Journal.kept) (Write.store (Direct.UserMap.countAddr s) v).journal := by
  have := Direct.UserMap.count_nat s
  have hs := s.isLt
  exact store (PhysicalJournal.countAvoidAny s v) (by omega) (.inl (by omega))

omit [Kernel.Proofs.NetworkConfig] in
theorem cellAvoid (s : Fin 16) {p : Nat} (hp : p < 67) (j : Fin 512) {n : Nat} {v : BitVec n}
    (hn : n ≤ 64) : Avoids (Wide Journal.kept) (Write.store (SlotMap.cell s p j) v).journal := by
  have g := SlotMap.cell_geometry s hp j
  have b := (show ∀ i : Fin 16, 0x1a00000 ≤ (c6iMetalLayout.slotPml4 i).toNat from by decide) s
  have hn8 : n/8 ≤ 8 := by omega
  exact store (PhysicalJournal.cellAvoid s hp j hn) (by omega) (.inr (by omega))

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a c : PlatformState} {k : Nat} {o : StepObs} {P : Addr → Prop}

abbrev Log (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  Avoid.OtherStep (Wide Journal.kept) w e sig

abbrev Hist (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  Leaf Keep w e sig

def LogR (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun t x y ob => Log w e sig t x y ob ∨ ReloadTick w e sig t x y ob

theorem original (h : Avoid.OtherStep (Wide P) w e sig k a c o) : Leaf P w e sig k a c o := by
  obtain ⟨⟨log,skip⟩,rx⟩ := h
  exact ⟨⟨log.mono (fun _ r => r.imp_left Or.inl),skip⟩,rx⟩

theorem frame (h : Avoid.OtherStep (Wide P) w e sig k a c o) :
    Frame FsRun.Metadata a.cpu.external c.cpu.external :=
  h.1.1.frame.mono fun _ m => .inl (.inr m)

theorem reload (h : LogR w e sig k a c o) :
    WithMetadata (SlotModel.UserAlloc.Vm.PLogR w e sig) k a c o := by
  rcases h with leaf | cr3
  · exact ⟨.inl (original leaf),frame leaf⟩
  · exact ⟨.inr cr3,cr3.stable fun p m => Keep.input p (.inr m)⟩

theorem leafVm {model : PlatformState} {k : Nat} {a c : PlatformState} {o : StepObs}
    (h : Log w e sig k a c o) : SlotModel.UserAlloc.Vm.VmLog w e sig model k a c o :=
  SlotModel.UserAlloc.Vm.leafVm (original h)

theorem histVm {model : PlatformState} {k : Nat} {a c : PlatformState} {o : StepObs}
    (h : Hist w e sig k a c o) : SlotModel.UserAlloc.Vm.VmLog w e sig model k a c o :=
  SlotModel.UserAlloc.Vm.histVm (original (P := HistKept) h)

end Kernel.Proofs.Direct.ProcessOutside.VmProof
