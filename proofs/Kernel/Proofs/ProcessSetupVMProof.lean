import Kernel.Proofs.ProcessSetupVM
import Kernel.Proofs.SetupPathFramed
import Kernel.Proofs.ProcessFilesInitialFrame
import Kernel.Proofs.ProcessSwitchSimple
import Kernel.Proofs.FamilyVmPhysEnd
import Kernel.Proofs.FamilyForkQueueRefused
import Kernel.Proofs.ProcessRunExecResources

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSetup
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalPlan VisitInvariant debugProtection)
open ProcessSwitch (byUser handlerEntry)
open SlotModel.UserAlloc.Vm
open SlotModel.SysTransition (IssuedCall)
open SlotModel.Schedule (HeldBytes ParkedBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k j l n : Nat} {ip : Addr}

private theorem memoryCut {K : Fin 16 → Addr → Prop} (s : ServiceAt w e sig b k j l)
    (metadataKept : ∀ p, FsRun.Metadata p → K 0 p)
    (park : ∀ p, ParkedBytes 1 p → K 0 p)
    (run : PhysicalPlan VisitInvariant w e sig b (MemEnd K w e sig b j 0)
      (j+1) (traceWith e sig b (j+1))) : ServiceCut w e sig b j l := by
  obtain ⟨_,_,plan⟩ := run
  obtain ⟨t,d,jt,tl,_,_,ans,_,_,_,_,frame,_⟩ :=
    byUser plan (fun step => step.priv) rfl s.entry.here.covered s.lt s.user.1
  exact ⟨t,d,by omega,tl,s.initial.metadata (frame FsRun.Metadata metadataKept),
    frame (ParkedBytes 1) park,.inl ans⟩

omit [Kernel.Proofs.NetworkConfig] in
private theorem parkedB (p : Addr) (hp : ParkedBytes 1 p) : KB 0 p := by
  have := hp.bounds
  exact lowB hp.input (by omega) (by unfold Window; omega) (by unfold Window; omega)
    (by unfold Window; omega)

omit [Kernel.Proofs.NetworkConfig] in
private theorem parkedU (p : Addr) (hp : ParkedBytes 1 p) : KU 0 p := by
  have := hp.bounds
  exact keptAt hp.input (by omega) (by unfold Window; omega) (by unfold Window; omega)
    (by unfold Window; omega)

private theorem memory (s : ServiceAt w e sig b k j l)
    (call : IssuedCall w e sig b j 0 n ip)
    (range : 18 ≤ (regRax (traceWith e sig b j).cpu).toNat ∧
      (regRax (traceWith e sig b j).cpu).toNat ≤ 20) : ServiceCut w e sig b j l := by
  have ent := handlerEntry s.entry
  have brk := memoryCut (K := KB) s (fun _ h => tableB (.inl h)) parkedB
  have unmap := memoryCut (K := KU) s (fun _ h => tableKept (.inl h)) parkedU
  have three : (regRax (traceWith e sig b j).cpu).toNat = 18 ∨
      (regRax (traceWith e sig b j).cpu).toNat = 19 ∨ (regRax (traceWith e sig b j).cpu).toNat = 20 := by
    omega
  rcases three with ok | ok | ok
  · exact brk (brkEnd ent call ok)
  · rcases mmapCover 0 (traceWith e sig b) j with h | h | h | h | h | h | h | h | h | h | h | h | h
    · have nr : regRax (traceWith e sig b j).cpu = 19 := BitVec.eq_of_toNat_eq (by rw [ok]; rfl)
      obtain ⟨_,sz,plan⟩ := SlotModel.SysTransition.History.framedPidAnswer call
        fun ent => SlotModel.SysTransition.History.framedAnswerPlan ent call.env
          (Phys.Framed.mmapRejectedAnswer ent.origin nr h)
      exact framedService s call (by unfold mmapRejectCost at sz; omega) plan
    · exact unmap (misalignedEnd ent call ⟨ok,h⟩)
    · exact unmap (outsideEnd ent call ⟨ok,h⟩)
    · exact unmap (tooLongEnd ent call ⟨ok,h⟩)
    · exact brk (smallEnd ent call ⟨ok,h⟩)
    · exact unmap (hugeMisalignedEnd ent call ⟨ok,h⟩)
    · exact unmap (hugeAboveEnd ent call ⟨ok,h⟩)
    · exact unmap (hugeTooLongEnd ent call ⟨ok,h⟩)
    · exact brk (hugeAllocEnd ent call ⟨ok,h⟩)
    · exact unmap (hugeShortEnd ent call ⟨ok,h⟩)
    · exact unmap (hugeEmptyEnd ent call ⟨ok,h⟩)
    · exact brk (freeAllocEnd ent call ⟨ok,h⟩)
    · exact brk (pageAllocEnd ent call ⟨ok,h⟩)
  · exact unmap (munmapEnd ent call ok)

open RunGuardCold.SysArch

private theorem arch (s : ServiceAt w e sig b k j l)
    (call : IssuedCall w e sig b j 0 n ip) (nr : regRax (traceWith e sig b j).cpu = 21) :
    ServiceCut w e sig b j l := by
  by_cases bad : SlotModel.SysArch.Bad (traceWith e sig b) j
  · obtain ⟨_,sz,plan⟩ := SlotModel.SysTransition.History.framedPidAnswer call
      (fun ent => SlotModel.SysTransition.History.framedAnswerPlan ent call.env
        (SlotModel.SysArch.Framed.rejectedAnswer ent.origin nr bad))
    exact framedService s call (by unfold SlotModel.SysArch.rejectedCost at sz; omega) plan
  have ent := handlerEntry s.entry
  obtain ⟨cost,pos,plan⟩ := acceptedPhys call nr (Classical.not_not.mp bad)
  have phys := archPhysPlan ent (debugProtection s.boot) plan.history
  obtain ⟨t,f,jt,tl,_,_,path0,len,ans⟩ :=
    byUser phys (fun step => step.priv) rfl ent.here.covered s.lt s.user.1
  have path : Span e sig (ArchStep w e sig) (j+1) (traceWith e sig b (j+1)) t f :=
    path0.map fun _ _ _ _ _ step => ArchPhys.arch step
  have src := ent.src
  have chk := (ent.log.user src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨owner,ch⟩ := src.user.system.channels
  obtain ⟨roles,channels⟩ := archRegistry call path ch
  have fixA := (ProcessDescriptors.Fixed.call src.user.system.fixed
    ⟨j,Nat.le_refl _,call.call.entered.1⟩ call).files_span
    ⟨j,Nat.le_succ _,call.call.entered.1⟩ rfl call.covered path fun step => step.files
  obtain ⟨files,bal,ends,_⟩ := archFiles call src.user path
  have svc := archInterval call s.boot src.user chk src.registered path
  obtain ⟨_,_,_,_,_,_,_,sched,my,words⟩ := ans.parts
  have sel := ans.selected
  refine ⟨t,f,by omega,tl,s.initial.metadata ((tableKeep ans.outer).mono fun _ hp => .inl hp),
    (heldKeep ans.outer 1 (by decide)).mono (fun _ hp => HeldBytes.ofParked hp),
    .inl ⟨0,?_⟩⟩
  exact ⟨⟨j+1,_,cost,ent.here,pos,path.map fun _ _ _ _ edge step => ArchStep.checked step edge b,len⟩,
    ⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩,
    ⟨my.pc.trans sched.pc,by rw [my.regs]; exact sched.sp,by rw [my.regs]; exact sched.tf,
      (my.mem.load (by direct_bounds)).trans sched.ret⟩,
    ⟨_,words.transfer my.mem⟩,ans.currentWord src.user,ans.runWord src.user,sel,ans.data,
    ans.conditions,
    ⟨roles,⟨owner,channels⟩,files,bal,ends,archTables call src.user path,sel.memory,
      svc.finish (ans.counters call),fixA⟩,
    svc.registration,ans.peers src,ans.resources s.boot src call path⟩

private theorem deniedFork (s : ServiceAt w e sig b k j l)
    (call : IssuedCall w e sig b j 0 n ip) (nr : regRax (traceWith e sig b j).cpu = 22) :
    ServiceCut w e sig b j l := by
  obtain ⟨_,sz,plan⟩ := SlotModel.SysTransition.History.framedPidAnswer call
    fun ent => SlotModel.SysTransition.History.framedAnswerPlan ent call.env
      (SlotModel.ProcessRun.ForkFramed.forkDeniedAnswer ent.origin nr s.fork)
  exact framedService s call (by omega) plan

private theorem deniedExec (s : ServiceAt w e sig b k j l)
    (call : IssuedCall w e sig b j 0 n ip) (nr : regRax (traceWith e sig b j).cpu = 23) :
    ServiceCut w e sig b j l := by
  obtain ⟨_,sz,plan⟩ := RunGuardCold.execDeniedPick s.entry.here s.entry.src s.entry.log call nr s.cap
  obtain ⟨t,d,jt,tl,_,_,pick⟩ :=
    byUser plan (fun step => step.1.kernel) rfl s.entry.here.covered s.lt s.user.1
  obtain ⟨_,_,visit,_⟩ := pick.post
  have tables : Frame FsRun.TableBytes (traceWith e sig b j).cpu.external d.cpu.external :=
    pick.records.mono fun _ hp => ⟨hp.records,hp.call 0⟩
  exact ⟨t,d,by omega,tl,s.initial.metadata (tables.mono fun _ hp => .inl hp),
    (visit.held 1 (by decide)).mono (fun _ hp => HeldBytes.ofParked hp),
    .inl ⟨_,pick.answer (by omega)⟩⟩

theorem serviceVM : ServiceVM := by
  intro w e sig b k j l n ip s call range
  by_cases mem : (regRax (traceWith e sig b j).cpu).toNat ≤ 20
  · exact memory s call ⟨range.1,mem⟩
  have rest : (regRax (traceWith e sig b j).cpu).toNat = 21 ∨
      (regRax (traceWith e sig b j).cpu).toNat = 22 ∨ (regRax (traceWith e sig b j).cpu).toNat = 23 := by
    omega
  rcases rest with nr | nr | nr
  · exact arch s call (BitVec.eq_of_toNat_eq (by rw [nr]; rfl))
  · exact deniedFork s call (BitVec.eq_of_toNat_eq (by rw [nr]; rfl))
  · exact deniedExec s call (BitVec.eq_of_toNat_eq (by rw [nr]; rfl))

end Kernel.Proofs.Direct.ProcessSetup
