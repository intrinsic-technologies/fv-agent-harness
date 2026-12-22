import Kernel.Proofs.RegistryPrivate

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World (InitialWorld)
open Kernel.Spec.Elf Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable Direct Direct.EntryRestore.Rep
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1050000

variable {m n : Ram} {p : Addr} {w : InitialWorld} {e : PlatformEnv}
  {sig : SignalSchedule} {b c d : PlatformState} {i k : Nat}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop} {x y : View}

namespace Metadata

abbrev Backed (m : Ram) := Wipe.boot.backed m

omit [Kernel.Proofs.NetworkConfig] in
private theorem byte (a : Addr) (v : UInt8) (h : Backed m) :
    Backed (PhysicalMemory.write m a v) := by
  intro q hq
  rw [peek_write]
  split
  · rfl
  · exact h q hq

omit [Kernel.Proofs.NetworkConfig] in
private theorem block (a len : Nat) (f : Nat → UInt8) (h : Backed m) :
    Backed (put m a len f) := by
  induction len with
  | zero => exact h
  | succ len ih =>
    rw [put_succ]
    exact byte _ _ ih

omit [Kernel.Proofs.NetworkConfig] in
private theorem word (a : Addr) (v : UInt32) (h : Backed m) :
    Backed (ramWriteU32 m a v) := by
  unfold ramWriteU32 ramWriteU16
  iterate 4 apply byte
  exact h

omit [Kernel.Proofs.NetworkConfig] in
private theorem blob (a : Addr) (data : ByteArray) (h : Backed m) :
    Backed (ramWriteBytes m a data) := by
  rw [writeBytes_eq]
  exact block _ _ _ h

omit [Kernel.Proofs.NetworkConfig] in
private theorem zeroes (a : Addr) (len : Nat) (h : Backed m) :
    Backed (ramWriteZeros m a len) := by
  rw [writeZeros_eq]
  exact block _ _ _ h

omit [Kernel.Proofs.NetworkConfig] in
private theorem modules (w : InitialWorld) (a : Addr) (key : Nat) (h : Backed m) :
    Backed (installBootModules w a key m).1 := by
  simp only [installBootModules]
  exact zeroes _ _ (word _ _ (word _ _ (blob _ _ (word _ _ (zeroes _ _ h)))))

omit [Kernel.Proofs.NetworkConfig] in
private theorem startup (e : PlatformEnv) (m : Ram) :
    let r := zeroPhysRange ⟨0x20d210#64,0x1200000-0x20d210⟩ m
    let r := put r 0x801000 32 (fun j => baByte e.bootSeed j)
    Backed (ramWriteU64 r 0x801020 e.bootEpochSec.toBitVec) := by
  dsimp only
  unfold ramWriteU64
  apply word
  apply word
  apply block
  intro a ha
  rw [peek_zero_range _ _ _ (by decide),ite_eq_left]
  · rfl
  change 0x20d210 ≤ a.toNat ∧ a.toNat < 0x1200000
  rw [Wipe.boot_area] at ha
  omega

private theorem installed_backed (hw : valid w) (e : PlatformEnv) (key : Nat) (m : Ram) :
    Backed (installBootTablesAndModules pin w e key m).1 := by
  unfold installBootTablesAndModules
  rw [hw.1.layoutIsC6iMetal]
  dsimp only
  iterate 6 apply word
  apply modules
  iterate 4 apply word
  apply blob
  apply blob
  exact startup e _

theorem boot (hb : Booted pin w e b) : Backed b.cpu.external := by
  obtain ⟨_,_,_,hr⟩ := (entry hb).memory
  intro a ha
  have lo : a.toNat < 0x100000000 := by rw [Wipe.boot_area] at ha; omega
  rw [hr,installed,hb.1.1.layoutIsC6iMetal,payload_frame hb.1 _ a (.inl lo)]
  exact PageBacking.paging (installed_backed hb.1 _ _ _ a ha)

omit [Kernel.Proofs.NetworkConfig] in
theorem frame (h : Backed m) (f : Frame Wipe.boot.area m n) : Backed n := by
  intro a ha
  rw [f a ha]
  exact h a ha

theorem cold (hb : Booted pin w e b) (atC : ColdPhase.At w e sig b k c) :
    Backed c.cpu.external := by
  apply frame (boot hb)
  apply (RunCold.retained hb atC.path).mono
  intro a ha
  rw [Wipe.boot_area] at ha
  unfold RunMac.LocalStore Workspace
  rw [InterruptFrame.inside]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem nic_init (h : Backed m) (hw : valid w) (f : Frame (nicFixed w) m n) : Backed n := by
  apply frame h
  refine f.mono fun a ha => ⟨Wipe.stable ha hw,(Wipe.separated ha hw).2.1,?_,?_⟩
  all_goals rw [Wipe.boot_area] at ha; unfold Window; omega

end Metadata

def consoleKeep (w : InitialWorld) (a : Addr) : Prop :=
  Resume.StableByte w a ∧ ¬ privatePage.contains a ∧ ¬ Window 0x800000 0x4000 a ∧
    ¬ Window 0x1220000 0x20000 a

omit [Kernel.Proofs.NetworkConfig] in
theorem ServiceInput.console (h : ServiceInput m) (hw : valid w)
    (f : Frame (consoleKeep w) m n) (back : Wipe.page.backed n) : ServiceInput n := by
  refine h.across_private (f.mono ?_) back
  rintro a ⟨ha,off⟩
  refine ⟨(service_fixed hw ha).1,off,?_,service_stack ha⟩
  unfold Window
  rcases ha with mem | cells
  · have := boot_bounds mem
    omega
  · have := loading_bounds (p := a) (cells.elim Or.inl (fun hf => .inr (.inl hf)))
    omega

end Kernel.Proofs.Registry
