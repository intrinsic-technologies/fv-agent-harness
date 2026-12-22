import Kernel.Proofs.FxStateSlot
import Kernel.Proofs.UserInstrFetch

namespace Kernel.Proofs.Direct.FxState
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open UserInstr (perturb)
set_option autoImplicit false
set_option maxHeartbeats 290000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore false

theorem slotOperands_frame {b c : Uart.Bus} (i : Fin 16) (h : Frame Workspace b.ram c.ram) :
    slotOperands c i = slotOperands b i := by
  have load (d n : Nat) (fits : d + n/8 ≤ 512) :
      memLoad c (slot i + BitVec.ofNat 64 d) n = memLoad b (slot i + BitVec.ofNat 64 d) n :=
    BusMemory.load_frame b c _ _ (slot_part i d _ fits).1 h (slot_part i d _ fits).byte
  dsimp only [slotOperands, operands]
  congr 1
  · exact load 0 32 (by decide)
  · exact load 4 32 (by decide)
  · exact load 8 64 (by decide)
  · exact load 16 64 (by decide)
  · exact load 24 32 (by decide)
  · funext j
    exact load (32+j%8*16) 80 (by omega)
  · funext j
    exact load (160+j%16*16) 128 (by omega)

variable (v : Operands) (st : UInt8) (m : Ram) (older : List (String × String))

private theorem st_perturb (s : BusCpu) :
    stResult v (perturb s st m older) = perturb (stResult v s) st m older := by
  unfold stResult
  generalize Runtime.intRange 0 7 = xs
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih => exact ih (stStep v i s)

private theorem xmm_perturb (s : BusCpu) :
    xmmResult v (perturb s st m older) = perturb (xmmResult v s) st m older := by
  unfold xmmResult
  generalize Runtime.intRange 0 15 = xs
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih => exact ih (xmmStep v i s)

private theorem tag_perturb (s : BusCpu) :
    tagged v (perturb s st m older) = perturb (tagged v s) st m older := by
  unfold tagged
  have p : processed (perturb s st m older) = perturb (processed s) st m older := rfl
  rw [p,st_perturb]
  generalize stResult v (processed s) = t
  rfl

theorem restoreResult_perturb (s : BusCpu) :
    restoreResult v (perturb s st m older) = perturb (restoreResult v s) st m older := by
  let t := scalar v (afterLoads (probe (transferInput s 4)) 5)
  have e : scalar v (afterLoads (probe (transferInput (perturb s st m older) 4)) 5) =
      perturb t st m older := rfl
  unfold restoreResult transferResult
  rw [e,tag_perturb,xmm_perturb]
  have finish (u : BusCpu) : finishStep (finishDecoded false (perturb u st m older)) =
      perturb (finishStep (finishDecoded false u)) st m older := rfl
  exact finish (xmmResult v (tagged v t))

theorem slotResult_perturb (s : BusCpu) (i : Fin 16) (st : UInt8) (m : Ram)
    (older : List (String × String)) (h : Frame Workspace s.external.ram m) :
    slotResult (perturb s st m older) i = perturb (slotResult s i) st m older := by
  unfold slotResult
  rw [slotOperands_frame (b := s.external) (c := (perturb s st m older).external) i h]
  exact restoreResult_perturb _ _ _ _ _

end Kernel.Proofs.Direct.FxState
