import Kernel.Proofs.ProcessFilesFollow
import Kernel.Proofs.UserCopyResolveTrack
import Kernel.Proofs.UserCopyFsOpen

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

copy_replay Kernel.Proofs.FileReplay [
  Kernel.Proofs.Direct.SlotModel.StackCopy.markTrack => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.markTrack,
  Kernel.Proofs.Direct.SlotModel.StackCopy.markStack => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.markStack,
  Kernel.Proofs.Direct.SlotModel.StackCopy.SCertU => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.SCertU,
  Kernel.Proofs.Direct.SlotModel.StackCopy.SCertU.bind => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.SCertU.bind,
  Kernel.Proofs.Direct.SlotModel.StackCopy.SCertU.issue => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.SCertU.issue,
  Kernel.Proofs.Direct.SlotModel.StackCopy.SCertU.done => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.SCertU.done,
  Kernel.Proofs.Direct.SlotModel.StackCopy.awayEntries => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.awayEntries,
  Kernel.Proofs.Direct.SlotModel.StackCopy.CopySite => Kernel.Proofs.Direct.SlotModel.StackCopy.Files.CopySite,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.issue => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.issue,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.done => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.done,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.bind => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.bind,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.weaken => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.weaken,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.memory => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.memory,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.memoryOp => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.memoryOp,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.memoryOpX => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.memoryOpX,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.issueX => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.issueX,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.iterate => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.iterate,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.ofStack => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.ofStack,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.self => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.self,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.atPc => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.atPc,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.keep => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.keep,
  Kernel.Proofs.Direct.SlotModel.HighCert.ATrackUS.journal_outside => Kernel.Proofs.Direct.SlotModel.HighCert.FileTrack.journal_outside
] in
  Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Str.Caller.zeroRest
  Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Str.Caller.enterRest
  Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Str.tameLoopP
  Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.copyEntryU
  Kernel.Proofs.Direct.SlotModel.StackCopy.SCert.headUS

namespace Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Str
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Proofs.Direct.UserCopy.Str (Running Post Outcome Leave)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem copyFile {P : View → Prop} {w : InitialWorld} {C : Prop} {K D : Addr → Prop}
    {J : Addr → UInt8 → Prop} {i : Fin 16} {s ret : Addr} {x : View}
    (c : SlotModel.UserCopy.Str.Caller i s ret x) (slot : C → i ≠ 0)
    (kfree : ∀ q, K q → ¬ KStack q)
    (away : ∀ l, l < x.regs[1].toNat → ¬ K (x.regs[6] + bump l)) :
    ∃ n, 0 < n ∧ HighCert.FileTrack P w C K D J n x (Post i s ret x) := by
  have validSite : Files.CopySite P x := by unfold Files.CopySite; rw [c.pc]; decide
  by_cases zero : x.regs[1] = 0
  · refine ⟨20,by decide,Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.StackCopy.SCert.headUS (n := 19) (push c) kfree (.inl (by rw [c.pc]; decide)) validSite ?_⟩
    rintro y ⟨sample,rfl⟩
    exact HighCert.FileTrack.ofStack
      (Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Str.Caller.zeroRest c zero sample) kfree
  have lt : 0 < x.regs[1].toNat :=
    Nat.pos_of_ne_zero fun eq => zero (BitVec.eq_of_toNat_eq eq)
  have lo := c.data.lo
  have hi := c.high
  obtain ⟨n,run⟩ :=
    Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Str.tameLoopP
      (P := P) (w := w) (j := 0) (D := D) (J := J) c slot kfree away
      x.regs[1].toNat lt (by omega)
  refine ⟨(19+n)+1,by omega,Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.StackCopy.SCert.headUS (push c) kfree (.inl (by rw [c.pc]; decide)) validSite ?_⟩
  rintro y ⟨sample,rfl⟩
  exact (HighCert.FileTrack.ofStack
    (Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Str.Caller.enterRest
      c zero (by omega) (by omega) sample) kfree).bind fun _ h => run h

end Kernel.Proofs.Direct.SlotModel.StackCopy.UserCopy.Str

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b : PlatformState} {k n : Nat} {o : StepObs} {s ret : Addr} {i : Fin 16}
  {x : View} {Q : View → Prop}

theorem copyBodyBefore {z : View} (call : Called x s z) (st : Stack s)
    (target : memLoad x.ram (s+184) 64 = ret)
    (caller : x.regs[7] = proc lm i) (buf : Buffer x.regs[2])
    (layout : Direct.UserMap.LayoutWords x.ram) (tree : UserState.Tree x.ram i)
    (back : UserRun.SlotBacked x.ram i) (slot : i ≠ 0)
    :
    ∃ n, 0 < n ∧ HighCert.FileTrack (fun _ => True) w True StackCopy.PhysKeep (fun _ => False) (fun _ _ => False) n z (Copied x s ret) := by
  have c := call.args st caller buf layout tree back
  have off : ∀ l, l < z.regs[1].toNat → ¬ StackCopy.PhysKeep (z.regs[6] + bump l) := by
    intro l hl
    rw [call.count] at hl
    rw [call.buf]
    exact pathOff buf l hl
  obtain ⟨n,pos,run⟩ := StackCopy.UserCopy.Str.copyFile (P := fun _ => True)
    (w := w) (C := True) (K := StackCopy.PhysKeep) (D := fun _ => False) (J := fun _ _ => False)
    c (fun _ => slot) (fun _ h hs => StackCopy.PhysKeep.stack_off hs h) off
  exact ⟨n,pos,run.weaken fun _ post => call.copied st buf target post⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
