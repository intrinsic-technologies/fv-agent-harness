import Kernel.Proofs.ServiceTailRearm

namespace Kernel.Proofs.Direct.DmaCold
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {cfg : Ena.Config} {m : Ram} {b : PlatformState}

def device : Ena.Device := { resetFinished := true }

structure Ready (b : PlatformState) : Prop where
  dev : b.nic.dev = device
  armed : Service.Shadow.Rearmed b.nic.cfg b.nic.dev b.cpu.external

theorem Ready.raise (h : Ready b) (signal : Option AsyncSignal) :
    Ready (raiseSignal signal b) := by
  rcases signal with _ | (_ | _) <;> exact ⟨h.dev,h.armed⟩

theorem armed_iff : Service.Shadow.Rearmed cfg device m ↔ Service.Armed cfg m := by
  constructor
  · intro h
    exact ⟨h.events,⟨h.fixed.caps,h.fixed.devSts,h.current⟩,h.fixed.ver,h.fixed.ctrlVer⟩
  · rintro ⟨events,⟨cap,sts,tail⟩,ver,ctrl⟩
    exact ⟨events,⟨cap,sts,ver,ctrl⟩,tail⟩

theorem Ready.poll (h : Ready b) : Service.Armed b.nic.cfg b.cpu.external := by
  apply armed_iff.mp
  rw [← h.dev]
  exact h.armed

theorem control (cfg : Ena.Config) (m : Ram) (i : Ena.Input) :
    serviceControl (beginStep cfg device m) i = beginStep cfg device m := by
  simp [serviceControl,beginStep,start,device]
  cases i.event <;> rfl

theorem finish (cfg : Ena.Config) (m : Ram) (i : Ena.Input) :
    finishRx (beginStep cfg device m) i = beginStep cfg device m := rfl

theorem io (h : Service.Shadow.Rearmed cfg device m) (i : Ena.Input) :
    applyBar0Writes cfg device m i = beginStep cfg device m := by
  unfold applyBar0Writes
  simp only [h.events,prepareService,List.foldl_nil,control,finish,
    List.foldl_cons,h.fixed.ver,h.fixed.ctrlVer,h.fixed.caps,h.fixed.devSts,h.current,↓reduceIte]
  rfl

theorem scratch (cfg : Ena.Config) (m : Ram) (w : RxWrite) :
    writeRxBuffer (start cfg device m) w = start cfg device m := by
  unfold writeRxBuffer
  split <;> rfl

theorem fragments (cfg : Ena.Config) (m : Ram) (f : ByteArray)
    (parts : List RxPart) (delay : Bool) :
    receiveParts (start cfg device m) f parts delay = none := by
  have empty : (decide (2 ≤ parts.length) &&
      decide (parts.length ≤ (start cfg device m).nic.ctrl.rxPool.length)) = false := by
    change (decide (2 ≤ parts.length) && decide (parts.length ≤ 0)) = false
    by_cases h : 2 ≤ parts.length
    · simp [show ¬ parts.length ≤ 0 by omega]
    · simp [h]
  unfold receiveParts
  rw [empty]
  rfl

theorem arrival (cfg : Ena.Config) (m : Ram) (f : ByteArray) (i : Ena.Input) :
    (receive i (start cfg device m) f).getD (start cfg device m) = start cfg device m := by
  unfold receive
  by_cases h : (! (start cfg device m).nic.resetting && decide (f.size > 0) &&
      decide (f.size < 65536)) = true
  · rw [h]
    cases i.rxAction f with
    | ignore | deliver => rfl
    | bufferOnly first count =>
      by_cases h' : (decide (count > 0) && decide (first + count ≤ f.size)) = true
      · simp only [h',scratch]
        rfl
      · simp only [Bool.eq_false_iff.mpr h']
        rfl
    | fragments parts =>
      simp only [fragments]
      rfl
  · rw [Bool.eq_false_iff.mpr h]
    rfl

theorem rx (cfg : Ena.Config) (m : Ram) (frame : Option ByteArray) (i : Ena.Input) :
    Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg device m frame i = beginStep cfg device m := by
  have fixed (ws : List RxWrite) :
      ws.foldl writeRxBuffer (start cfg device m) = start cfg device m := by
    induction ws with
    | nil => rfl
    | cons w ws ih => rw [List.foldl_cons,scratch,ih]
  unfold Kernel.Proofs.Checked.Ena.deliverAsyncRx
  rw [fixed]
  cases frame with
  | none => rfl
  | some f => exact arrival cfg m f i

theorem journal (h : Service.Shadow.Rearmed cfg device m)
    (frame : Option ByteArray) (i : Ena.Input) :
    Kernel.Proofs.Checked.Ena.deviceJournal cfg device m frame i = [] := by
  unfold Kernel.Proofs.Checked.Ena.deviceJournal
  rw [io h]
  change (beginStep cfg device m).journal ++
    (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg device m frame i).journal = []
  rw [rx]
  rfl

theorem Ready.afterStep {e : PlatformEnv} {a : PlatformState} {o : StepObs}
    (step : Kernel.Proofs.Checked.Platform.step e a = .next b o) (dev : b.nic.dev = device) : Ready b := by
  obtain ⟨t,_,rfl,rfl⟩ := retired_iff.mp step
  exact ⟨dev,Service.rearmed e a t⟩

end Kernel.Proofs.Direct.DmaCold
