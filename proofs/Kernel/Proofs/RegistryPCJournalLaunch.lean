import Kernel.Proofs.ScheduleRunIretPlan
import Kernel.Proofs.RegistryPCJournalPlan
import Kernel.Proofs.RegistryUser
import Kernel.Proofs.ScheduleRunSource

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry.PC.Journal
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Direct Direct.Schedule Direct.Schedule.UserReturn
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b c : PlatformState} {ip usp f : Addr} {x : View} {m : Ram} {i : Fin 16} {o : StepObs}

def Exit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => CheckedReturn w e sig k a c o ∧ NicExec.SafeJournal (storesAt e (raiseSignal (sig k) a))

def Controlled (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => Exit w e sig k a c o ∧ RunControl a

theorem Controlled.live (h : Controlled w e sig k b c o) : Live.Tracked w e sig k b c o :=
  h.1.1.elim SlotModel.KernelChecked.live fun ctl => ctl.1.live

theorem iret (handler : SlotModel.KernelHandler w e sig) (env : EnvValid c6iMetalLayout e)
    (ready : SlotModel.Ready w e b) (state : SlotModel.KernelState b)
    (root : b.cpu.CR3 = c6iMetalLayout.slotPml4 i) (sys : UserState.System b.cpu)
    (mem : BootMemory b.cpu.external) (dbg : b.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0)
    (p : SlotModel.Schedule.Popped m x) (mt : Matches x (view b))
    (stack : UserStack x.ram ip usp (SysTransition.sanitize f)) (low : ip.toNat < 2^47) :
    Resume.PlanCost e sig (Controlled w e sig) 1 k b (fun _ c => Entered i x ip usp c ∧ DataExit b c) := by
  have pc : b.cpu.RIP = 0x2071c6 := mt.pc.trans p.pc
  refine Live.single (G := Resume.Eligible sig)
    (I := fun _ a => SlotModel.Ready w e a ∧ SlotModel.KernelState a ∧ SlotModel.Kept b a ∧
      SlotModel.DataKept b a ∧ Matches (view b) (view a) ∧
      Frame (Resume.StableByte w) b.cpu.external a.cpu.external ∧ a.cpu.MXCSR = b.cpu.MXCSR)
    ⟨ready,state,.refl _,.refl _,.refl _,.refl _,rfl⟩ ?_ ?_
  · rintro j a _ _ ⟨ha,sa,keep,data,ma,fr,mx⟩ blocked
    have raised := ha.raise (sig j)
    have clear : ¬ Resume.Pending (raiseSignal (sig j) a) :=
      fun pend => blocked ⟨pend,raised.free,raised.run.movss⟩
    have memory := mem.stable ready.world fr
    have off : a.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0 := by rw [data.debugctl,dbg]
    obtain ⟨c,o,edge,ctl,user,out,log,carry⟩ := UserReturn.handoff env ha sa clear (keep.root.trans root)
      (sys.transfer keep.regs) memory.image (memory.slot ha.toBoundary) off p (mt.trans ma) stack low
    have desc : Frame Descriptors.Area b.cpu.external a.cpu.external :=
      fr.mono fun _ hp => (slot_fixed ready.world (.inl (.inr hp))).1
    have ipAt : a.cpu.RIP = 0x2071c6 := ma.pc.trans pc
    have control : RunControl a := ⟨fun _ => ipAt.symm ▸ UserReturn.encoded.1,ha.masked⟩
    exact ⟨c,o,edge,⟨⟨.inr ⟨ctl,log,user.source.slot.user.cpl⟩,by rw [ctl.stores]; exact .nil⟩,control⟩,
      ⟨user,out.before data desc mx⟩,carry⟩
  · rintro j a _ _ ⟨ha,sa,keep,data,ma,fr,mx⟩ go
    have ipAt : a.cpu.RIP = 0x2071c6 := ma.pc.trans pc
    have text : inText a.cpu.RIP := ipAt.symm ▸ UserReturn.encoded.1
    obtain ⟨d,c,o,r,t⟩ := handler ha sa.segments text go
    obtain ⟨post,res⟩ := SlotModel.Kept.resume ha t.ready t.trip t.mx
    exact ⟨_,c,t.trip.detour
      ⟨⟨.inl (.inl (.enter t)),.enter t.trip.delivery⟩,fun _ => text,ha.masked⟩
      ⟨⟨.inl (.inl (.leave t)),.leave t.trip.restore⟩,entered t⟩,
      ⟨t.ready,t.kernel sa,keep.trans post,data.trans t.data,ma.trans res,fr.trans t.trip.restore.frame,
        (pauses_mxcsr t.kernelDetour.span).trans mx⟩,t.consumes⟩

end Kernel.Proofs.Registry.PC.Journal
