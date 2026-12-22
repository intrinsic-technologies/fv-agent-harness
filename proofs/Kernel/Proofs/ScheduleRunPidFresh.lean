import Kernel.Proofs.ScheduleRunLogVisit
import Kernel.Proofs.SysTransitionPidRegistered
import Kernel.Proofs.FsRunVisitUser
import Kernel.Proofs.RegistryPCManaged
import Kernel.Proofs.SysTransitionPidPending

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Schedule (procTF)
open Kernel.Proofs.Direct.SlotModel.Schedule (VisitStep LoggedVisit Visit successor successor_ne
  owner modeAddr switch_visit)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr)
open Kernel.Proofs.Direct.RunService (Registration)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

structure PidFresh (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (entry sp : Addr)
    (k : Nat) (x : PlatformState) (l : Nat) (y : PlatformState) : Prop where
  logs : Span e sig (Direct.Schedule.Logged e sig (VisitStep w e sig i)) k x l y
  split : LoggedVisit w e sig i entry sp k x l y
  user : Assembly.User w e sig b l y (successor i)
  registration : Registration e sig b l y
  control : RunControl y
  pending : PidPending (traceWith e sig b) j i (successor i) x y
  saved : memLoad y.cpu.external (procTF i + 112) 64 = pidValue (traceWith e sig b j) i
  owned : owner y.cpu.external = (slotNum (successor i)).setWidth 32
  mode : memLoad y.cpu.external (modeAddr (successor i)) 32 = 0
  pc : y.cpu.RIP = entry
  rsp : y.cpu.GPR[4] = sp
  rax : y.cpu.GPR[0] = 0

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {j n k l : Nat} {i : Fin 16} {ip entry sp : Addr}

private theorem freshUser (p : PidVisit w e sig b j n i ip k x)
    (hb : Booted pin w e b) (common : Assembly.Commons w e sig b k x)
    (run : memLoad x.cpu.external (fieldAddr (successor i) 688) 32 = 1)
    (logs : Span e sig (Direct.Schedule.Logged e sig (VisitStep w e sig i)) k x l y)
    (visit : Visit w e sig i entry sp k x l y) (dev : Assembly.Device w e sig b l y) :
    Assembly.User w e sig b l y (successor i) := by
  obtain ⟨lo,cov,atK⟩ := p.index
  obtain ⟨owners,ch⟩ := common.channels
  have old : Registry.ChannelState (traceWith e sig b) k owners :=
    ⟨⟨j,by omega,p.issued.call.entered.1⟩,common.roles,ch⟩
  have next := old.framed (P := Direct.Schedule.Recorded e sig (VisitStep w e sig i))
    atK cov logs (fun step => ⟨step.2.roles,step.2.files⟩)
  have fixN := ProcessDescriptors.Fixed.framed common.fixed ⟨j,by omega,p.issued.call.entered.1⟩
    (P := Direct.Schedule.Recorded e sig (VisitStep w e sig i))
    atK cov logs (fun step => ⟨step.2.roles,step.2.files⟩)
  have fr := logs.fold (fun _ z => Frame Registry.fileBytes x.cpu.external z.cpu.external)
    (.refl _) (fun _ _ _ _ prev _ step => prev.trans step.1.2.files)
  obtain ⟨cpu,tables⟩ := visit.userCut hb common.tables p.conditions.mxcsr logs
  obtain ⟨files,balanced,ends,_⟩ :=
    FsRun.file_fields common.files common.balanced common.ends fr cpu.conditions.present
  have pos := FsRun.visit_position run visit
  exact ⟨cpu,⟨next.roles,⟨owners,next.channels⟩,files,balanced,ends,tables,cpu.ready.memory,dev,fixN⟩,
    pos.1,pos.2⟩

theorem PidVisit.freshReturn (p : PidVisit w e sig b j n i ip k x)
    (hb : Booted pin w e b) (common : Assembly.Commons w e sig b k x)
    (reg : Registration e sig b k x)
    (run : memLoad x.cpu.external (fieldAddr (successor i) 688) 32 = 1)
    (logs : Span e sig (Direct.Schedule.Logged e sig (VisitStep w e sig i)) k x l y)
    (split : LoggedVisit w e sig i entry sp k x l y) :
    PidFresh w e sig b j i entry sp k x l y := by
  obtain ⟨dev,registration⟩ := common.device.loggedVisit hb p.index.2.1 split reg
  have visit := split.visit
  have user := freshUser p hb common run logs visit dev
  have ctl := visit.control
  obtain ⟨_,_,_,_,_,changed,_,fresh⟩ := visit
  obtain ⟨_,_,_,_,_,_,restore,pop,_,_,out,zero⟩ := fresh
  have pending := p.queued.pidAfterIret (successor_ne i) (changed.preserved i).held
    restore pop out.entered
  have fr := ((restoredOwners restore).trans (poppedOwners pop)).trans
    (out.entered.frame.mono fun _ hp => hp.input)
  have fp : Inside OwnerBytes 0x20d1f8 4 :=
    ⟨fpuOwner.1,fpuOwner.2.1,fun _ lo hi => .inr ⟨lo,hi⟩⟩
  exact ⟨logs,split,user,registration,ctl,pending,pending.words.result.read,
    (fr.load (n := 32) fp).trans changed.atRestore.owned,
    Registry.launch_reset restore pop out.entered,out.entered.pc,out.entered.rsp,zero⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
