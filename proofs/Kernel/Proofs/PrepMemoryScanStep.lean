import Kernel.Proofs.PrepMemoryScanStore

namespace Kernel.Proofs.Direct.PrepMemory
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open LoaderSpan PrepMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {m : Ram} {x : View}
variable {i : Nat} {a : Addr} {b : ByteArray}

def nonemptyCost (i : Nat) (r : PhysRange) :=
  limitCost i + (8+4) + (spanCost r + reloadCost r)

theorem scan_nonempty (hw : valid w) (hi : i < 4)
    (ip : x.pc = 0x20aa21) (regs : ScanRegs l i x) (s : ScanState w l e m i x.ram)
    (src : Module l w x.ram i a b) (pos : 0 < b.size) (fields : Endpoints ⟨a,b.size⟩ x) :
    PrepCert.Cert w l (nonemptyCost i ⟨a,b.size⟩) x (ScannedOne w l e m i) := by
  have ok := checks hw src (Nat.ne_of_gt pos)
  unfold nonemptyCost
  refine (scan_to_call hi src.safe ok ip regs fields).bind fun y args => ?_
  refine (args.2.call src.safe pos hi (args.1.symm ▸ s.bank)).bind fun z post => ?_
  obtain ⟨eq,back⟩ := args.2.back post
  rw [args.1] at eq
  have slots : ScanSlots l z.ram := by
    rw [eq]
    exact s.slots.frame (savedPair_top _ hi _)
  have bank : Bank z.ram := by
    rw [eq]
    exact savedPair_bank s.bank _ _
  apply (scan_resume hi ok back slots bank).weaken
  rintro t ⟨pc,ram,kept⟩
  refine ⟨pc,kept,?_⟩
  rw [ram,eq]
  exact s.save hi src pos

def fileTests (i : Nat) (a : Addr) (b : ByteArray) : Nat :=
  if b.size = 0 then 2 + (3+2) else nonemptyCost i ⟨a,b.size⟩

theorem scan_file (hw : valid w) (hi : i < 4)
    (ip : x.pc = 0x20a9f1) (regs : ScanRegs l i x) (s : ScanState w l e m i x.ram)
    (src : Module l w x.ram i a b) :
    PrepCert.Cert w l (2 + (2 + fileTests i a b)) x (ScannedOne w l e m i) := by
  refine (scan_read ip regs src).bind fun _ pair => ?_
  refine (scan_select pair.1 pair.2.2.1 pair.2.2.2 src).bind fun z out => ?_
  obtain ⟨pc,ram,g,fields⟩ := out
  have eq := ram.trans pair.2.1
  have state : ScanState w l e m i z.ram := eq.symm ▸ s
  have data : Module l w z.ram i a b := eq.symm ▸ src
  unfold fileTests
  by_cases zero : b.size = 0
  · rw [ite_eq_left zero] at pc ⊢
    exact scan_empty hw hi pc g state data zero
  · rw [ite_eq_right zero] at pc ⊢
    exact scan_nonempty hw hi pc g state data (Nat.pos_of_ne_zero zero) fields

def scanCost (w : InitialWorld) (l : Loader) (i : Nat) :=
  2 + (2 + fileTests i (source l i) ((Loader.modules w)[i]?.getD ByteArray.empty)) + 4

theorem scan_step (hw : valid w) (hi : i < l.sources.length) (h : Cursor w l e m i x) :
    PrepCert.Cert w l (scanCost w l i) x (Cursor w l e m (i+1)) := by
  have lim := count h.state.loader
  have lt := hi
  rw [h.state.loader.modules.1] at lt
  obtain ⟨a,src⟩ := lookup_index h.state.loader lt
  have ip := h.pc
  rw [ite_eq_right (Nat.ne_of_lt hi)] at ip
  rw [scanCost,source_eq src,src.file]
  exact (scan_file hw (by omega) ip h.regs h.state src).bind fun _ out => scan_next hi out

theorem scan_loop (e : PlatformEnv) (hw : valid w)
    (left : Nat) (eq : i + left = l.sources.length) :
    ∃ n, ∀ {m x}, Cursor w l e m i x → PrepCert.Cert w l n x (Cursor w l e m l.sources.length) := by
  induction left generalizing i with
  | zero =>
    have last : i = l.sources.length := eq
    subst i
    exact ⟨0,fun h => .done h⟩
  | succ k ih =>
    obtain ⟨n,next⟩ := ih (i := i+1) (by omega)
    refine ⟨scanCost w l i + n,fun h => ?_⟩
    exact (scan_step hw (by omega) h).bind fun _ post => next post

end Kernel.Proofs.Direct.PrepMemory
