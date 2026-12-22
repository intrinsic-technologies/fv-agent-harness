import Kernel.Proofs.ProcessOutsideRandomTrack
import Kernel.Proofs.ProcessOutsideVisits
import Kernel.Proofs.ProcessOutsidePlan
import Kernel.Proofs.ProcessOutsideRoute
import Kernel.Proofs.ProcessOutVectorFinish
import Kernel.Proofs.ProcessFilesPool
import Kernel.Proofs.HighCopyPool
import Kernel.Proofs.RunServiceCpuFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (CodeCheck StoresAvoid trap_bar)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option pp.structureInstances false

namespace Random
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {a c : PlatformState}
  {k : Nat} {o : StepObs} {i : Fin 16}

abbrev Tick :=
  Kernel.Proofs.OutsideRandom.Kernel.Proofs.Direct.SlotModel.RandomRow.RandomTick

theorem frame (hw : valid w) (hit : Tick i w e sig k a c o) :
    KeptTick SlotModel.SysSeek.ReadByte k a c o := by
  have sec := (CodeCheck.control hit).1
  have d := CodeCheck.dropRx (CodeCheck.dropSlot hit)
  refine ⟨sec.priv.1,?_,?_⟩
  · have miss : StoresAvoid SlotModel.SysSeek.ReadByte e sig k a :=
      fun p v mem hp => d.1.2.1.1 p v mem (.inr hp)
    obtain ⟨_,ret,fr⟩ := RunService.cpu_frame sec.replays miss
    refine fr.trans (device_frame_on sec.edge ret sec.dma (trap_bar sec) ?_)
    intro p hp
    have := ScheduleProof.Wait.records hp
    unfold FsRun.Records at this
    unfold NicMemory
    rw [nic_addr hw]
    change ¬ ((0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) ∨
      (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000))
    omega
  have miss : StoresAvoid c6iMetalLayout.ramfsPool.contains e sig k a := by
    intro p v mem hp
    have outer := ProcessFiles.poolOutside hw hp
    have log := sec.journal mem outer.2 outer.1.1
    have lo := Nat.le_trans (c6iMetalLayout_slotBounds i).1 log.1
    have hi : p.toNat < 47 * 2^30 := hp.2
    exact (Nat.not_lt_of_ge lo) hi
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame sec.replays miss
  exact fr.trans (device_frame_on sec.edge ret sec.dma (trap_bar sec)
    (Direct.HighCopy.PoolBacked.off_nic hw))

end Random

theorem randomRow (route : Route) (wide : WideReply) : Row (fun r => r = 33) := by
  intro w e sig b j i n ip t entry call nr cov lt
  change (regRax (traceWith e sig b j).cpu).toNat = 33 at nr
  rcases toPoint rfl entry.here.covered lt (route call nr (by decide))
      (Preserves.of_step fun _ s => metadata s.2) with
    done | ⟨l,jl,hl,before,k,a,pre,ent,hist,sel,kp,dk,x,y,fresh,hd,mt⟩
  · exact .inl done
  have hw := entry.here.boot.1
  have inp := SlotModel.RandomRow.entryInputs call entry.src pre hist sel fresh hd mt
  have hm : restricted w (traceWith e sig b l).cpu.external :=
    SlotModel.UserAlloc.Vm.restrictedSpan (model := b)
      ((pre.map fun _ _ _ _ _ s => ⟨s.tick b,KeyHandoff.GuardCheck.pid s⟩).trans
        (hist.map fun _ _ _ _ _ s => (RunGuardCold.Altered.Step.ofHistory s).checked))
      entry.here.restricted
  obtain ⟨_,plan⟩ :=
    Kernel.Proofs.OutsideRandom.Kernel.Proofs.Direct.SlotModel.RandomRow.bodyPaired
      (sig := sig) (l := l) hw call.env b inp sel.root hm
  rcases toPoint rfl (cov.mono (Nat.le_of_lt hl)) (Nat.le_of_lt hl) plan.history.toPrefix
      (Preserves.of_step fun _ hit => metadata ((Random.frame hw hit.1.1).2.1.mono
        fun _ hp => .inl (.inl hp))) with
    done | ⟨r,lo,hi,after,path,_,⟨_,_,⟨⟨res,kc⟩,_⟩⟩,_⟩
  · exact .inl (before.trans done)
  have body : Span e sig (RunGuardCold.Fresh.Tick w e sig b) l (traceWith e sig b l)
      r (traceWith e sig b r) :=
    path.map fun _ _ _ _ _ h => .inr (.inr h.2)
  have secure : Span e sig (SlotModel.HighCert.TrapSecure (fun _ => False)
      (SlotModel.RandomRun.UserWrite i) w e sig) l (traceWith e sig b l) r (traceWith e sig b r) :=
    path.map fun _ _ _ _ _ h => (CodeCheck.control h.1.1).1
  have mxB := RunGuardCold.mxcsrSpan path fun h =>
    (CodeCheck.dropRx (CodeCheck.dropSlot h.1.1)).1.2.1.2
  have rp := SlotModel.RandomRow.randomFinish entry.src call pre ent hist sel.ready sel.kernel kp dk
    fresh hd mt body secure mxB res kc
  have value : (view (traceWith e sig b r)).regs[0] ≠ KernelObjects.Dispatch.kBlock := by
    obtain ⟨_,_,_,_,_,_,z,out,rel,_⟩ := res
    have hv : (view (traceWith e sig b r)).regs[0] = z.regs[0] := by rw [rel.regs]
    intro eq
    apply out.active
    rw [← hv,eq]
  have ne : l ≠ r := by
    intro eq
    have first := inp.args.pc
    rw [eq,rp.reply.pc] at first
    contradiction
  exact wide entry call (widenWrite entry call rp) value (by omega) (Nat.le_of_lt hi) (before.trans after)

end Kernel.Proofs.Direct.ProcessOutside
