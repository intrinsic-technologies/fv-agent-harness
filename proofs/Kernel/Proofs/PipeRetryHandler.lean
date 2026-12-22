import Kernel.Proofs.PipeRetryPlan
import Kernel.Proofs.ProcessPipeCallInterface

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PipeRetry
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Execution
open ProcessPipeCall SlotModel SlotModel.SysTransition
open SlotModel.Schedule (roundSlot retrySp)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a c : PlatformState} {u : Option (Fin 16)} {ret : Addr}
  {idle flag wr : Bool} {first n d t r m : Nat} {p : ProcessView.Rings.Pipe}

def stack (idle wr : Bool) : Addr :=
  if wr then retrySp idle - 104 else retrySp idle - 56

theorem handlerEntry
    (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag d x t a)
    (number : (procWord (roundSlot first n) x.cpu.external 14).toNat = ProcessView.scalar wr)
    (sel : selected a.cpu.external (roundSlot first n) a.cpu.GPR[6] p wr) :
    HandlerEntry w e a (roundSlot first n) p wr (stack idle wr) 0x20858a := by
  cases wr with
  | false =>
    obtain ⟨ready,call,stk,ctx,_,arg⟩ := ParkHandler.readEntry h (BitVec.eq_of_toNat_eq number)
    exact ⟨ready,h.facts.segments,parkCode h.facts,sel,call,stk,ctx,arg,by decide⟩
  | true =>
    obtain ⟨ready,src⟩ := ParkHandler.writeEntry h (BitVec.eq_of_toNat_eq number)
    exact ⟨ready,h.facts.segments,parkCode h.facts,sel,src⟩

theorem handlerReturn
    (h : RunGuardCold.ParkHandler w e sig b u ret idle first n flag d x t a)
    (number : (procWord (roundSlot first n) x.cpu.external 14).toNat = ProcessView.scalar wr)
    (history : Span e sig (RunGuardCold.ParkTick w e sig b) t a r c) (elapsed : t + m ≤ r)
    (secure : Span e sig (SlotModel.HighCert.TrapSecure (fun _ => False)
      (handlerStores w (roundSlot first n) wr) w e sig) t a r c)
    (mx : FxState.ValidMXCSR a.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR)
    (res : SlotModel.HighCert.TrapResult (fun _ => False) w e a
      (handlerPost w a (roundSlot first n) wr (stack idle wr) 0x20858a) c)
    (kc : Direct.SysTransition.kernelCode c.cpu.CS) :
    RunGuardCold.ParkReturn w e sig b u ret idle flag
      (procWord (roundSlot first n) x.cpu.external 14) t a m r c ∧
      AttemptFrame (roundSlot first n) a c := by
  have st := retrySp_cases idle
  have hw := h.facts.boot.1
  have prior := SlotModel.HighCert.TrapSecure.priorBlock secure h.facts.prior
  cases wr with
  | false =>
    change SlotModel.HighCert.TrapResult (fun _ => False) w e a
      (SysRead.Post (roundSlot first n) (retrySp idle - 56) 0x20858a (view a)) c at res
    have low := readLowFrame st res
    have high := readHighFrame st res
    exact ⟨RunGuardCold.ParkReturn.ofEffects h.facts history elapsed
      (readRetryReturn st h.facts.back res) prior mx
      (fun v _ => readPreserved low high v) (fun v => .inl (readState low v))
      (readEffects h.facts st secure res)
      (readOrigin h.facts res kc fun q hq => high q (area_high hq)),
      readAttemptFrame hw (SysRead.retry_stack st) res⟩
  | true =>
    change SlotModel.HighCert.TrapResult (fun _ => False) w e a
      (DwordCompare.Write.RawPost w (view a) (roundSlot first n)
        (retrySp idle - 104) 0x20858a) c at res
    have src : DwordCompare.Write.Source w (roundSlot first n) (retrySp idle - 104)
        0x20858a (view a) := (ParkHandler.writeEntry h (BitVec.eq_of_toNat_eq number)).2
    have fr := writeKeptFrame src res
    have low := writeLowFrame fr
    have boot := writeBootFrame fr
    have driver := writeDriverFrame src res
    have kb : SlotModel.Kept a c := res.2.2.1
    have backing : Direct.HighCert.Backing a.cpu.external c.cpu.external := res.2.2.2.2.2.1
    obtain ⟨y,out,rel,_⟩ := res.2.2.2.2.2.2
    have mem : Frame Inputs y.ram (view c).ram :=
      rel.mem.mono fun _ hp => Direct.HighCert.Support.inputs _ hp
    have tab : FsRun.RuntimeTables w c.cpu.external :=
      (out.tables src).1.frame (mem.mono fun _ hp => FsRun.Records.input hp)
    have ch : FsRun.SameChannels a.cpu.external c.cpu.external :=
      (out.tables src).2.trans (FsRun.TableBytes.channels
        (mem.mono fun _ hp => FsRun.Records.input (FsRun.TableBytes.records hp)))
    exact ⟨RunGuardCold.ParkReturn.ofEffects h.facts history elapsed
      (writeRetryReturn st h.facts.back src res) prior mx
      (fun v _ => peerFrameOf low boot v) (fun v => .inl (readState low v))
      (parkEffectsOf h.facts secure kb backing low boot driver tab ch)
      (readOrigin h.facts res kc boot),writeAttemptFrame hw src res⟩

end Kernel.Proofs.Direct.PipeRetry
