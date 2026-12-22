import Kernel.Proofs.CertificateLift
import Kernel.Proofs.DescriptorsTables
import Kernel.Proofs.InterruptFrameMemory
import Kernel.Proofs.RoleLoaderImage

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def Extra (p : Addr) : Prop :=
  (0x20d1f0 ≤ p.toNat ∧ p.toNat < 0x20d1fc) ∨
  (0x123fff8 ≤ p.toNat ∧ p.toNat < 0x1240000)

def Workspace (p : Addr) : Prop := Direct.Workspace p ∨ Extra p

def Inputs (p : Addr) : Prop := Direct.Inputs p ∨ RoleLoader.Area p

def Present (m : Ram) : Prop := ∀ p, Inputs p → (peek m p).isSome

variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState} {p : Addr} {m t : Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem Workspace.input (hp : Workspace p) : Direct.Inputs p := by
  rcases hp with old | fields | stack
  · exact .inl old
  · exact .inr (.inr (.inl (by unfold inData; omega)))
  · exact .inr (.inl (.inr (by omega)))

omit [Kernel.Proofs.NetworkConfig] in
theorem Workspace.device (hw : valid w) (hp : NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) : ¬ Workspace p := by
  rintro (old | more)
  · exact Direct.Workspace.device hw hp old
  unfold NicMemory at hp
  rw [nic_addr hw] at hp
  change DeviceSafe p at hp
  unfold DeviceSafe at hp
  unfold Extra at more
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Workspace.code (hp : imm p) : ¬ Workspace p := by
  unfold imm inText inRO at hp
  unfold Workspace Extra Direct.Workspace
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Workspace.tables (hp : BootPT.used p) : ¬ Workspace p := by
  unfold BootPT.used at hp
  unfold Workspace Extra Direct.Workspace
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Workspace.descriptors (hp : Descriptors.Area p) : ¬ Workspace p := by
  unfold Descriptors.Area at hp
  unfold Workspace Extra Direct.Workspace
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Workspace.scratch (hp : NmiFrameBytes awsInterruptProfile p) : ¬ Workspace p := by
  rw [InterruptFrame.inside] at hp
  unfold Workspace Extra Direct.Workspace
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Workspace.modules (hp : RoleLoader.Area p) : ¬ Workspace p := by
  unfold RoleLoader.Area at hp
  unfold Workspace Extra Direct.Workspace
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Workspace.fixed (hw : valid w) (hp : Fixed w p) : ¬ Workspace p := by
  rintro (old | more)
  · exact Direct.Workspace.fixed hw hp old
  rcases hp with code | payload | out
  · exact Workspace.code code (.inr more)
  · have := (payload_iff hw _ _).mp payload
    unfold Extra at more
    omega
  apply out
  rcases more with fields | stack
  · left
    change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
    omega
  · right; left
    change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1600000
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Inputs.stable (hw : valid w) (hp : Inputs p) : Resume.StableByte w p := by
  rcases hp with old | area
  · exact Direct.Inputs.stable hw old
  unfold RoleLoader.Area at area
  constructor
  · rw [InterruptFrame.inside]
    omega
  · intro h
    have hd := nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid h
    unfold NicMemory at hd
    rw [nic_addr hw] at hd
    change DeviceSafe p at hd
    unfold DeviceSafe at hd
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem nextPid : Inside Workspace 0x20d1f4 4 :=
  ⟨by decide,by decide,fun _ lo hi => .inr (.inl
    ⟨Nat.le_trans (by decide) lo,Nat.lt_of_lt_of_le hi (by decide)⟩)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem stack {a : Addr} {n : Nat} (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat+n ≤ 0x1240000) :
    Inside Workspace a n := by
  refine ⟨by omega,by omega,fun p l h => ?_⟩
  exact .inl (.inr (.inl ⟨by omega,by omega⟩))

omit [Kernel.Proofs.NetworkConfig] in
theorem descriptor (r : RoleLoader.Role) : Inside Inputs r.desc 8 := by
  obtain ⟨lo,hi,_⟩ := r.bounds
  exact ⟨by omega,by omega,fun _ l h => .inr (.inl (by omega))⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem source (r : RoleLoader.Role) : Inside Inputs r.source 0x180000 := by
  obtain ⟨_,_,lo,hi⟩ := r.bounds
  exact ⟨by omega,by omega,fun _ l h => .inr (.inr (by omega))⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Present.direct (h : Present m) : Direct.Present m := fun q hq => h q (.inl hq)

omit [Kernel.Proofs.NetworkConfig] in
theorem Present.frame (h : Present m) (hf : Frame Inputs m t) : Present t := by
  intro q hq
  rw [hf q hq]
  exact h q hq

omit [Kernel.Proofs.NetworkConfig] in
theorem Present.write (h : Present m) (d : Write) : Present (d.ram m) := by
  cases d with
  | none => exact h
  | store a v => exact fun q hq => memStore_isSome m a v q (h q hq)

end Kernel.Proofs.Direct.LoaderBoundary
