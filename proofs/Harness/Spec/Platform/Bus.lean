import Harness.Spec.Platform.NicReplay
import Harness.Spec.Platform.Route

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.Device
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Layout
open Harness.Spec.Runtime Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Statement

structure Bus where
  cfg : Ena.Config
  dev : Ena.Device
  index : Nat
  cursor : Nat
  ram : Ram

structure Attached (s : PlatformState) (b : Bus) : Prop where
  nic : s.nic = ⟨b.cfg, b.dev⟩
  index : s.stepNum = b.index
  cursor : s.rxCursor = b.cursor
  ram : Nic.mask b.cfg s.cpu.external = b.ram

structure External where
  input : Ena.Input
  frame : Option ByteArray

def environment (e : PlatformEnv) (n : Nat) : External :=
  ⟨e.nicInput n, e.rxFrames n⟩

def visible (o : StepObs) : StepObs :=
  { mmioWrites := o.mmioWrites, txFrames := o.txFrames, rxFrames := o.rxFrames,
    deviceJournal := o.deviceJournal }

def react (b : Bus) (u : External) (m : Ram) : Bus × StepObs :=
  let tx := Ena.applyBar0Writes b.cfg b.dev m u.input
  let rx := Ena.deliverAsyncRx b.cfg tx.nic tx.ram u.frame u.input
  (⟨b.cfg, rx.nic, b.index + 1, b.cursor + rx.rxFrames.length, Nic.mask b.cfg rx.ram⟩,
    { mmioWrites := tx.mmioWrites, txFrames := tx.txFrames, rxFrames := rx.rxFrames,
      deviceJournal := Ena.deviceJournal b.cfg b.dev m u.frame u.input })

variable {b : Bus} {u : External} {x y : Ram}

theorem react_of_reads (eq : Nic.Agree b.cfg x y)
    (h : let io := Ena.applyBar0Writes b.cfg b.dev y u.input
         let io' := Ena.applyBar0Writes b.cfg b.dev x u.input
         let rx := Ena.deliverAsyncRx b.cfg io.nic io.ram u.frame u.input
         let rx' := Ena.deliverAsyncRx b.cfg io'.nic io'.ram u.frame u.input
         io'.nic = io.nic ∧ io'.mmioWrites = io.mmioWrites ∧ io'.txFrames = io.txFrames ∧
         io'.journal = io.journal ∧
         rx'.nic = rx.nic ∧ rx'.rxFrames = rx.rxFrames ∧ rx'.journal = rx.journal) :
    react b u x = react b u y := by
  obtain ⟨_, h2, h3, h4, h5, h6, h7⟩ := h
  have hj : Ena.deviceJournal b.cfg b.dev x u.frame u.input =
      Ena.deviceJournal b.cfg b.dev y u.frame u.input := by
    simp only [Ena.deviceJournal, h4, h7]
  have hram : Nic.Agree b.cfg
      (Ena.deliverAsyncRx b.cfg (Ena.applyBar0Writes b.cfg b.dev x u.input).nic
        (Ena.applyBar0Writes b.cfg b.dev x u.input).ram u.frame u.input).ram
      (Ena.deliverAsyncRx b.cfg (Ena.applyBar0Writes b.cfg b.dev y u.input).nic
        (Ena.applyBar0Writes b.cfg b.dev y u.input).ram u.frame u.input).ram := by
    rw [Ena.deviceJournal_replays, Ena.deviceJournal_replays, hj]
    exact Nic.replayWrites_agree eq _
  simp only [react, h2, h3, h5, h6, Nic.mask_eq.mpr hram, hj]

abbrev Stores := List (BitVec 64 × UInt8)

def applyStores (m : Ram) (xs : Stores) := xs.foldl (fun a p => a.insert p.1 p.2) m

def advance (b : Bus) (u : External) (xs : Stores) := react b u (applyStores b.ram xs)

end JobChannel.HTTPS.Agent.Device
