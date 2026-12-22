import Kernel.Proofs.FileExecDecision
import Kernel.Proofs.FileExecEntry
import Kernel.Proofs.ProcessFilesPhysical
import Kernel.Proofs.ProcessPathSemantics
import Kernel.Proofs.ProcessSwitchFrame
import Kernel.Proofs.AssemblyExecStartLookup
import Kernel.Proofs.ProcessRunCallReads
import Kernel.Proofs.NicAdminGetcwdNoEntAnswer

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Exec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.SymbolRegions
open Direct.ProcessRun (entryAddr fieldAddr field_nat field_load)
open SlotModel.ProcessRun (ExecRoute)
open SlotModel.ProcessRun.ExecPre (AtResolveUser routeOutside setupRecords lookupOutside LookupKeep)
open SlotModel.SysTransition (AtDispatchEntry IssuedCall OutsideCall)
open SlotModel.TrapLanding.Debug.Visits (Controlled)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open ProcessView.Files (Inode Can AtPath PathAt)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 700000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c d x : PlatformState} {i : Fin 16} {j k l n : Nat} {ip : Addr} {u z y : View}

def Authorized (x : PlatformState) (i : Fin 16) : Prop :=
  ∀ path, PathAt x i x.cpu.GPR[7].toNat path →
    ∃ f, AtPath x.cpu.external path f ∧
      Can x.cpu.external f (Transport.procField ProcessView.link x i ProcessView.link.procUidOff).toNat 1

structure Source (x c : PlatformState) (i : Fin 16) : Prop where
  original : ProcessPath.Source x c i x.cpu.GPR[7].toNat
  addr : (view c).regs[6].toNat = x.cpu.GPR[7].toNat
  uid : memLoad c.cpu.external (fieldAddr i 700) 32 =
    (Transport.procField ProcessView.link x i ProcessView.link.procUidOff).toBitVec

omit [Kernel.Proofs.NetworkConfig] in
theorem insideField (i : Fin 16) {off : Nat} (hi : off + 4 ≤ 912) :
    Inside FsRun.Records (fieldAddr i off) 4 := by
  unfold Inside
  rw [field_nat i (by omega)]
  exact ⟨by omega,by omega,fun _ _ _ => by unfold FsRun.Records; omega⟩

theorem callerField (src : AtDispatchEntry w e sig b j i ip k a)
    (route : ExecRoute i (view a) u) (start : AtResolveUser u.regs u.ram z)
    (mt : Matches z (view c)) {off : Nat} (lo : 688 ≤ off) (hi : off + 4 ≤ 912) :
    memLoad c.cpu.external (fieldAddr i off) 32 =
      memLoad (traceWith e sig b j).cpu.external (fieldAddr i off) 32 := by
  have inside := insideField i hi
  have outside := SlotModel.ProcessRun.call_outside_field i lo hi
  have both : Inside (fun p => Inputs p ∧ OutsideCall i p) (fieldAddr i off) 4 :=
    ⟨inside.1,inside.2.1,fun p l h => ⟨(inside.2.2 p l h).input,outside.2.2 p l h⟩⟩
  exact ((setupRecords start mt).load (n := 32) inside).trans
    ((routeOutside src route).load (n := 32) both)

theorem source (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (Controlled (SlotModel.TrapLanding.Debug.Logged.Checked w e sig))
      (j+1) (traceWith e sig b (j+1)) k a)
    (src : AtDispatchEntry w e sig b j i ip k a)
    (body : Span e sig (SlotModel.SysTransition.Driver.Framed.Step w e sig) k a l c)
    (route : ExecRoute i (view a) u) (start : AtResolveUser u.regs u.ram z)
    (mt : Matches z (view c)) : Source (traceWith e sig b j) c i := by
  have hw := ent.here.boot.1
  have fr : Frame FsRun.Metadata (traceWith e sig b j).cpu.external c.cpu.external :=
    ((routeOutside src route).mono fun _ hp =>
      ⟨(FsRun.TableBytes.records (.inl hp)).input,metaOut hp⟩).trans
      ((setupRecords start mt).mono fun _ hp => FsRun.TableBytes.records (.inl hp))
  refine ⟨⟨MetaAgree.of_agreeOn (FsRun.metadata_agreement fr) (by simp [ramfsInvSupport]),
    (callerField src route start mt (off := 724) (by decide) (by decide)).symm,?_⟩,?_,
    (callerField src route start mt (off := 700) (by decide) (by decide)).trans
      (field_load _ i (off := 700) (by decide))⟩
  · have first : Frame (UserState.Reads i) (traceWith e sig b j).cpu.external
        (traceWith e sig b (j+1)).cpu.external := by
      rintro p (slot | page | desc)
      · rw [call.call.result]
        exact SlotModel.SysTransition.callSlot hw ent.src.user.cpu.conditions.precise e (sig j) n ip i p slot
      · exact ent.log.frame p (.inr (.inr (.inl page.1)))
      · exact ent.log.frame p (.inr (.inl ⟨desc.1,Nat.lt_of_lt_of_le desc.2 (by decide)⟩))
    have rest := SlotModel.ProcessRun.dispatch_reads call.env hw
      (pre.map fun _ _ _ _ _ h => h.1.1.1) (SlotModel.SysTransition.Driver.Framed.Step.path body) i
    intro data bytes
    exact ProcessSwitch.bytesAt (ProcessSwitch.unchanged ent.src.user.cpu.ready.slot.focus
      (first.trans rest)) bytes
  · obtain ⟨_,_,_,_,_,di,_⟩ := Direct.SysTransition.saved_arguments (traceWith e sig b j).cpu ip
    rw [mt.regs,start.path,route.path,src.origin.regs,di]

omit [Kernel.Proofs.NetworkConfig] in
theorem records (start : AtResolveUser u.regs u.ram z) (mt : Matches z (view c))
    (post : ProcessPath.Post c i 0x123fdb0 0x205039 y) (out : Matches y (view d)) :
    Frame FsRun.Records c.cpu.external d.cpu.external := by
  intro p hp
  have safe : LookupKeep p := by
    unfold FsRun.Records at hp
    unfold LookupKeep Window
    omega
  exact (out.mem p hp.input).trans (post.signed.frame p (lookupOutside start mt safe))

omit [Kernel.Proofs.NetworkConfig] in
theorem authorized (src : Source x c i) (links : ProcessPath.Links x.cpu.external)
    (start : AtResolveUser u.regs u.ram z) (mt : Matches z (view c))
    (post : ProcessPath.Post c i 0x123fdb0 0x205039 y) (out : Matches y (view d))
    {f : Inode} (ok : Accepted i (view d) f) : Authorized x i := by
  intro path pa
  have success := ok.ok
  rw [out.regs] at success
  have found := post.lookup success src.original src.addr links pa
  refine ⟨f,found.present f ?_,?_⟩
  · have word : Inside Inputs 0x123fe7c 4 :=
      ⟨by decide,by decide,fun _ l h => SlotModel.Workspace.input (.inr (.inl (by
        simp only [BitVec.reduceToNat] at l h
        omega)))⟩
    rw [mt.regs,start.ino,ok.index,out.mem.load (n := 32) word]
  · have keep := records start mt post out
    have fr : Frame FsRun.Metadata c.cpu.external d.cpu.external :=
      keep.mono fun _ hp => FsRun.TableBytes.records (.inl hp)
    have eq : MetaAgree c.cpu.external d.cpu.external :=
      MetaAgree.of_agreeOn (FsRun.metadata_agreement fr) (by simp [ramfsInvSupport])
    have uid := (keep.load (n := 32) (insideField i (off := 700) (by decide))).trans src.uid
    have can : Can d.cpu.external f (memLoad d.cpu.external (fieldAddr i 700) 32).toNat 1 :=
      ok.permission
    rw [uid] at can
    unfold Can at can ⊢
    rw [mode_read,owner_read,← eq.mode f.isLt,← eq.uid f.isLt] at can
    rw [mode_read,owner_read,src.original.«meta».mode f.isLt,src.original.«meta».uid f.isLt]
    exact can

end Kernel.Proofs.Direct.ProcessFiles.Exec
