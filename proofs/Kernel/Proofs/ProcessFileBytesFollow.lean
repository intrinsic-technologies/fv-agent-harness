import Kernel.Proofs.ProcessFileBytesTrack
import Kernel.Proofs.SlotModelTables

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.RamfsWrite
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open _root_.Kernel.Proofs.Direct.SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {C : Prop} {K : Addr → Prop} {P : Ram → Prop}
    {e : PlatformEnv} {sig : SignalSchedule} {n i : Nat} {b : PlatformState}
    {I : Resume.Post} {x : View} {Q : View → Prop}

def ByteTrack.Cursor (w : InitialWorld) (C : Prop) (K : Addr → Prop) (P : Ram → Prop)
    (e : PlatformEnv) (start : PlatformState) (I : Resume.Post) (Q : View → Prop) :
    Resume.Assertion Nat :=
  fun n i b => HighCert.Ready w e b ∧ Trap.Segments b ∧ Kept start b ∧ DataKept start b ∧
    Trap.Caches start b ∧ Direct.HighCert.Backing start.cpu.external b.cpu.external ∧ I i b ∧
    ∃ x, ByteTrack w C K P n x Q ∧ HighCert.Matches (fun _ => False) x (view b) ∧
      Frame (Resume.StableByte w) x.ram b.cpu.external

def ByteTrack.Tick (w : InitialWorld) (C : Prop) (K : Addr → Prop) (P : Ram → Prop)
    (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  CodeCheck (fun _ => False) (HighCopy.PoolLog w) w e sig
    (fun k a c o => TameKcR C K e sig k a c o ∧ P a.cpu.external)

theorem ByteTrack.normal {start : PlatformState}
    (stable : ∀ {m r}, P m → Frame (Resume.StableByte w) m r → P r)
    (safe : Direct.HighCert.Protects w (HighCopy.PoolLog w))
    (policy : HighCert.Policy e sig
      (HighCert.TrapSecure (fun _ => False) (HighCopy.PoolLog w) w e sig) (fun _ => False) I) :
    Resume.Normal e sig (ByteTrack.Tick w C K P e sig) (Resume.Eligible sig)
      (ByteTrack.Cursor w C K P e start I Q) (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n i b ⟨h,seg,prior,data,cache,back,inv,x,proof,hx,fr⟩ more blocked
  obtain ⟨j,rfl⟩ : ∃ j, n = j+1 := ⟨n-1,by omega⟩
  rw [ByteTrack] at proof
  have one : CodeCursor (fun _ => False) (HighCopy.PoolLog w) w e sig
      (TameKcR C K e sig) start I (fun y => ByteTrack w C K P j y Q) 1 i b :=
    ⟨h,seg,prior,data,cache,back,inv,x,SysTransition.ATrackTP.trapCodeR proof.2,hx,fr⟩
  obtain ⟨m,c,o,eq,edge,step,after,carry⟩ := codeNormal safe policy one (by decide) blocked
  have zero : m = 0 := by omega
  subst m
  obtain ⟨h',seg',prior',data',cache',back',inv',y,fin,hy,fy⟩ := after
  cases fin with
  | done rest =>
    exact ⟨j,c,o,rfl,edge,⟨⟨step.1.1,step.1.2,stable proof.1 fr⟩,step.2⟩,
      ⟨h',seg',prior',data',cache',back',inv',y,rest,hy,fy⟩,carry⟩

end Kernel.Proofs.Direct.SlotModel.RamfsWrite
