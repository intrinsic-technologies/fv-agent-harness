import Kernel.Proofs.UserRunHistory
import Kernel.Proofs.PrepMsrUserInstrBitmap

namespace Kernel.Proofs.Direct.UserRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k j : Nat} {a b c d z : PlatformState} {i : Fin 16} {o r : StepObs} {t : BusCpu}

theorem TableFrame.bitmap (h : TableFrame b c) (io : UserInstr.PortBitmap b.cpu.external) :
    UserInstr.PortBitmap c.cpu.external := io.frame h.fields

variable [Kernel.Proofs.NetworkConfig]

theorem TableFrame.bitmapBoot (h : TableFrame b c) (boot : Booted pin w e b) :
    UserInstr.PortBitmap c.cpu.external := h.bitmap (.boot boot)

theorem TableFrame.fetchBitmap (h : TableFrame b c) (boot : Booted pin w e b)
    (x : Option AsyncSignal) :
    UserInstr.PortBitmap (fetchInput (input e (raiseSignal x c))).external.ram :=
  (h.trans (.raise c x)).bitmapBoot boot

theorem AtUser.decoderInputs (src : AtUser w sig k i c)
    (atK : RunSecurity.At I w e sig b k c) (tables : TableFrame b c) :
    let a := raiseSignal (sig k) c
    let s := fetchInput (input e a)
    UserInstr.DecoderState (bindAt e a) i s ∧ UserInstr.OperandState s ∧
      WordAt s.external.ram 0x1200018 0x00cf13000000ffff ∧
      UserInstr.PortBitmap s.external.ram ∧ FxState.ValidMXCSR s.MXCSR := by
  obtain ⟨decoder,extra,word,mx⟩ := src.inputs (e := e) atK.boot.2.1
  exact ⟨decoder,extra,word,tables.fetchBitmap atK.boot (sig k),mx⟩

end Kernel.Proofs.Direct.UserRun
