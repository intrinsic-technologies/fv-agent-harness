import Kernel.Proofs.ProcessSetupVectorCalls
import Kernel.Proofs.ProcessSetupVectorWrite
import Kernel.Proofs.FamilyVectorIOFreshWrite

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSetup
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold RunGuardCold.Fresh
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

namespace Vector
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k j l n : Nat} {ip : Addr}

theorem writeBody {a c : PlatformState}
    (channels : ∀ i, NoRegular a.cpu.external i)
    (res : SlotModel.HighCert.TrapResult (fun _ => False) w e a
      (Rows.WritevDoneF w 0x123fda0 0x200cae (view a)) c) :
    SlotModel.HighCert.TrapResult (fun _ => False) w e a
      (SlotModel.VectorIO.Writev.WritevDone w 0x123fda0 0x200cae (view a)) c ∧
    Frame FsRun.Metadata a.cpu.external c.cpu.external := by
  obtain ⟨rd,sc,kp,dk,cache,back,y,out,rel,fr⟩ := res
  have driver : Frame SlotModel.DwordCompare.Write.DriverWindow (view a).ram y.ram := by
    apply out.drv.mono
    intro q hq
    unfold SlotModel.DwordCompare.Write.DriverWindow at hq
    unfold SlotModel.DwordCompare.Write.FilterDriverWindow
    exact ⟨by omega,hq.2⟩
  have post := out.chan.keep channels
  refine ⟨⟨rd,sc,kp,dk,cache,back,y,⟨out.pc,out.sp,out.bx,out.bp,out.r12,out.r13,out.r14,
    out.r15,out.kept,driver,out.high,out.tables,out.chan.same⟩,rel,fr⟩,post.trans ?_⟩
  exact rel.mem.mono fun _ hp =>
    Direct.HighCert.Support.inputs _ (FsRun.TableBytes.records (.inl hp)).input

theorem writev (frames : ScalarFrames) (src : ServiceAt w e sig b k j l)
    (call : IssuedCall w e sig b j 0 n ip) (nr : regRax (traceWith e sig b j).cpu = 3) :
    ServiceCut w e sig b j l := by
  have entry := physical src
  obtain ⟨c0,front⟩ := VisitRead.entryPlan entry call (cost := 183)
    fun o => VectorVisit.routedWritev o nr
  obtain ⟨m,plan⟩ := Cost.bindVariable front.history
    (S := fun t c => Replied w e sig b j 0 ip t c ∧ ProcessFiles.Initial c.cpu.external) (by
    rintro u h ⟨span,_,req,hm,_,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd,mt⟩
    have hd3 : SlotModel.SysTransition.Handler y 3 0x200cae x := by rw [nr] at hd; exact hd
    have dispatch := dispatchTables ent fresh hd3 mt
    have channels (i : Fin 16) : NoRegular h.cpu.external i :=
      frames.channels (frames.noRegular src i) (FsRun.TableBytes.channels dispatch)
    have initial := src.initial.metadata (dispatch.mono fun _ hp => .inl hp)
    obtain ⟨ready,seg,caller,env,fs,_,io,code⟩ :=
      writevFreshEntry call entry.src pre ent hist rd kc fresh hd3 mt
    obtain ⟨nb,_,steps⟩ := Rows.plan (C := (0 : Fin 16) ≠ 0) (sig := sig) (j := u)
      call.env caller env (by decide) id ready seg fs io code
    have path := VisitRead.bodyPlan0 entry call (by rw [nr]; decide) span req hm pre ent hist rd kp fresh hd3 mt
      steps (fun _ _ hp => SlotModel.SysTransition.PoolLog.not_dma hp)
      (fun _ _ hp => SlotModel.SysTransition.PoolLog.not_nic entry.here.boot.1 hp)
    refine ⟨nb,path.weaken ?_⟩
    rintro _ c ⟨body,secure,mx,res,kc2⟩
    obtain ⟨out,kept⟩ := writeBody channels res
    exact ⟨finishAt entry.src call pre ent hist rd kp dk fresh hd3 mt
      (writevEndAt kc body secure mx out kc2),initial.metadata kept⟩)
  exact serviceReply src call (by rw [nr]; unfold Assembly.Slice.RetryNumber; decide)
    (cost := c0+183+m) (by omega) plan

end Vector

theorem serviceVectorOf (frames : ScalarFrames) : ServiceVector := by
  intro w e sig b k j l n ip src call nr
  rcases nr with read | write | wait | poll
  · exact Vector.readv src call (BitVec.eq_of_toNat_eq (by rw [read]; rfl))
  · exact Vector.writev frames src call (BitVec.eq_of_toNat_eq (by rw [write]; rfl))
  · exact Vector.wait4 src call (BitVec.eq_of_toNat_eq (by rw [wait]; rfl))
  exact Vector.poll src call (BitVec.eq_of_toNat_eq (by rw [poll]; rfl))

end Kernel.Proofs.Direct.ProcessSetup
