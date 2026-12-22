import Kernel.Proofs.Device
import Kernel.Proofs.ServiceOpen

namespace Kernel.Proofs.Direct.Service
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {cfg : Ena.Config} {m n : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {t : Kernel.Proofs.Checked.Ena.Step cfg n}

openEnaInternals

def lastStore (ws : List DmaWrite) (p : Addr) : Option DmaWrite :=
  ws.reverse.find? fun w => w.addr == p

theorem replay_byte (m : Ram) (ws : List DmaWrite) (p : Addr) :
    peek (Ena.replayWrites m ws) p =
      match lastStore ws p with
      | some w => some w.value
      | none => peek m p := by
  have reverse (xs : List DmaWrite) :
      peek (Ena.replayWrites m xs.reverse) p =
        match xs.find? (fun w => w.addr == p) with
        | some w => some w.value
        | none => peek m p := by
    induction xs with
    | nil => rfl
    | cons w xs ih =>
      have push : Ena.replayWrites m (xs.reverse ++ [w]) =
          PhysicalMemory.write (Ena.replayWrites m xs.reverse) w.addr w.value := by
        unfold Ena.replayWrites
        rw [List.foldl_append]
        rfl
      rw [List.reverse_cons,push,peek_write,ih]
      by_cases ha : w.addr = p <;> simp [ha]
  simpa only [List.reverse_reverse,lastStore] using reverse ws.reverse

variable {b c : PlatformState} {e f : PlatformEnv} {u v : BusCpu} {w : InitialWorld}

theorem complete_byte (e : PlatformEnv) (b : PlatformState) (u : BusCpu) (p : Addr) :
    let x := complete e b u
    peek x.1.cpu.external p =
      match lastStore x.2.deviceJournal p with
      | some w => some w.value
      | none => peek u.external.ram p := by
  have eq : (complete e b u).1.cpu.external =
      Ena.replayWrites u.external.ram (complete e b u).2.deviceJournal :=
    (ena_replay b.nic.cfg b.nic.dev u.external.ram (e.rxFrames b.stepNum) (e.nicInput b.stepNum)).symm
  dsimp only
  rw [eq]
  exact replay_byte _ _ _

end Kernel.Proofs.Direct.Service
