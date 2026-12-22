import Kernel.Proofs.FsSyscallPipe2Final
import Kernel.Proofs.SysCallDup2InstallTables

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport Kernel.Spec.World
open Kernel.Proofs.KernelObjects.FdPipe (openFile pipeHeader procAddr slotAddr FdTables)
open Kernel.Proofs.SymbolRegions (fdInvSupport)
open Kernel.Proofs.Direct.FsRun (writeEnd writeHeader TableBytes Records Metadata RuntimeTables)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
local notation "lm" => Direct.FsRun.lm

def Outer (p : Addr) : Prop := p.toNat < 0x20d210 ∨ (0x222ae0 ≤ p.toNat ∧ p.toNat < 0x1000000)

section
variable {m0 a : Ram} {i : Fin 16} {q j1 j2 f0 f1 : Nat}

theorem stack_outer (m : Ram) (s : Addr) {k : Nat} (v : BitVec k) (lo : 0x1000000 ≤ s.toNat)
    (hi : s.toNat + k/8 ≤ 2^64) : Frame Outer m (memStore m s v) :=
  Frame.afterWrite _ _ _ (.refl _) hi fun p hp l _ => by unfold Outer at hp; omega

theorem stack_records (m : Ram) (s : Addr) {k : Nat} (v : BitVec k) (lo : 0x629300 ≤ s.toNat)
    (hi : s.toNat + k/8 ≤ 2^64) : Frame Records m (memStore m s v) :=
  Frame.afterWrite _ _ _ (.refl _) hi fun p hp l _ => by unfold Records at hp; omega

theorem installed_outer (A0 A1 : BitVec 16) (F0 F1 : BitVec 8) (hf0 : f0 < 32) (hf1 : f1 < 32) :
    Frame Outer a (installed a i f0 f1 A0 A1 F0 F1) := by
  have s0 := Fcntl.slot_nat i (fd_small hf0)
  have s1 := Fcntl.slot_nat i (fd_small hf1)
  have g0 := Fcntl.flag_nat i (fd_small hf0)
  have g1 := Fcntl.flag_nat i (fd_small hf1)
  rw [ofNat64 hf0] at s0
  rw [ofNat64 hf1] at s1
  have hi := i.isLt
  unfold installed
  refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _
    (Frame.afterWrite _ _ _ (.refl _) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_
  all_goals first
    | (intro p hp l u; unfold Outer at hp; omega)
    | omega

theorem alloc_outer (hq : q < 16) (h1 : j1 < 128) (h2 : j2 < 128) :
    Frame Outer m0 (allocRam m0 q j1 j2) := by
  have f0 : Frame Outer m0 (hdrRam m0 q) :=
    (header_frame (m := m0) hq).mono fun _ hp w => by unfold Outer at hp; unfold Window at w; omega
  have f1 : Frame Outer (hdrRam m0 q) (writeEnd (hdrRam m0 q) (openFileAddr lm j1) q false) :=
    (row_frame h1 false).mono fun _ hp w => by unfold Outer at hp; unfold Window at w; omega
  have f2 : Frame Outer (midRam m0 q j1) (writeEnd (midRam m0 q j1) (openFileAddr lm j2) q true) :=
    (row_frame h2 true).mono fun _ hp w => by unfold Outer at hp; unfold Window at w; omega
  unfold allocRam
  refine (((f0.trans f1).trans ?_).trans f2).trans (stack_outer _ _ _ (by decide) (by decide))
  unfold midRam
  exact stack_outer _ _ _ (by decide) (by decide)

theorem tables_records {m n : Ram} (f : Frame Records m n) (h : FdTables m) : FdTables n := by
  have agree : AgreeOn fdInvSupport m n := by
    have bounds : ∀ r ∈ fdInvSupport, 0x20d210 ≤ r.start ∧ r.start + r.size ≤ 0x222ae0 :=
      by decide +kernel
    intro r hr k hk
    have := bounds r hr
    symm
    apply f
    unfold Records
    rw [addr_nat (by omega)]
    constructor <;> omega
  exact Kernel.Proofs.KernelObjects.FdPipe.FdTables.stable agree h

theorem alloc_tables (hq : q < 16) (h1 : j1 < 128) (h2 : j2 < 128) (h : FdTables m0) :
    FdTables (allocRam m0 q j1 j2) := by
  unfold allocRam midRam
  exact tables_records (stack_records _ _ _ (by decide) (by decide)) (rowInit_tables h2 hq true
    (tables_records (stack_records _ _ _ (by decide) (by decide)) (rowInit_tables h1 hq false
      (header_tables hq h))))

theorem installed_tables {A0 A1 : BitVec 16} (F0 F1 : BitVec 8) (hf0 : f0 < 32) (hf1 : f1 < 32)
    (v0 : A0.toNat ≤ 128) (v1 : A1.toNat ≤ 128) (h : FdTables a) :
    FdTables (installed a i f0 f1 A0 A1 F0 F1) :=
  (Dup2.install_tables _ i (fd_small hf1) A1 v1 F1).1
    ((Dup2.install_tables a i (fd_small hf0) A0 v0 F0).1 h)

end

section
variable {s m0 r0 r : Ram} {i q : Fin 16} {f0 f1 : Fin 32} {j1 j2 : Fin 128}
  {A0 A1 : BitVec 16} {F0 F1 : BitVec 8} {V0 V1 : BitVec 32} {w : InitialWorld}

theorem final_runtime (rt : RuntimeTables w s) (pre : Frame Records s m0)
    (eq : r0 = memStore (memStore (installed (allocRam m0 q.val j1.val j2.val) i f0.val f1.val
      A0 A1 F0 F1) 0x123fed8 V0) 0x123fedc V1)
    (post : Frame Records r0 r) (a0 : A0.toNat = j1.val+1) (a1 : A1.toNat = j2.val+1)
    (ne : j1 ≠ j2) (fne : f0 ≠ f1)
    (free0 : memLoad s (fdAddr lm i f0) 16 = 0#16) (free1 : memLoad s (fdAddr lm i f1) 16 = 0#16)
    (zero1 : memLoad s (openFileAddr lm j1.val) 32 = 0#32)
    (zero2 : memLoad s (openFileAddr lm j2.val) 32 = 0#32)
    (unused : (pipeHeader s q).used = 0) : RuntimeTables w r := by
  have preT : Frame TableBytes s m0 := pre.mono fun _ => TableBytes.records
  have postT : Frame TableBytes r0 r := post.mono fun _ => TableBytes.records
  have h1 := j1.isLt
  have h2 := j2.isLt
  have bal := balanced_installed rt.balanced (final_installed preT eq postT a0 a1 ne fne)
    free0 free1 zero1 zero2 ne fne
  have en := ends_installed rt.ends (final_ends preT eq postT ne) (start_refs zero1) (start_refs zero2)
    unused ne
  subst eq
  have tables : FdTables r :=
    tables_records post (tables_records (stack_records _ _ _ (by decide) (by decide))
      (tables_records (stack_records _ _ _ (by decide) (by decide))
        (installed_tables F0 F1 f0.isLt f1.isLt (by omega) (by omega)
          (alloc_tables q.isLt h1 h2 (tables_records pre rt.files)))))
  have metaF : Frame Metadata s r := by
    have mid : Frame Outer m0 _ :=
      (((alloc_outer (m0 := m0) q.isLt h1 h2).trans
        (installed_outer (i := i) A0 A1 F0 F1 f0.isLt f1.isLt)).trans
        (stack_outer _ 0x123fed8 V0 (by decide) (by decide))).trans
        (stack_outer _ 0x123fedc V1 (by decide) (by decide))
    refine ((pre.mono fun _ hp => ?_).trans (mid.mono fun _ hp => ?_)).trans (post.mono fun _ hp => ?_)
    all_goals
      unfold Metadata at hp
      first
        | (unfold Records; rcases hp with hp | hp <;> (try unfold Window at hp) <;> constructor <;> omega)
        | (unfold Outer; rcases hp with hp | hp <;> (try unfold Window at hp) <;> omega)
  exact ⟨rt.boot.tables metaF tables,rt.dir.metadata metaF,tables,bal,en⟩
end

end Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
