import Kernel.Proofs.NicExecPrologue
import Kernel.Proofs.NicBarInit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open Kernel.Spec.Guarantees.Definitions
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {i j : Nat} {b c d : PlatformState} {m : Ram}

def Preserved (w : InitialWorld) (p : Addr) :=
  Resume.StableByte w p ∧ ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p ∧
    ¬ Window 0x1220000 0x20000 p ∧ ¬ Window 0x62a9c0 48 p

omit [Kernel.Proofs.NetworkConfig] in
theorem Preserved.offSetup {p : Addr} (hp : Preserved w p) : OffSetup p := by
  unfold Preserved Window at hp
  unfold OffSetup Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem responseFrame (m : Ram) :
    Frame (fun p => ¬ Window 0xa8000000 8192 p) m (NicBar.programResponse m) := by
  change Frame _ m (memStore (memStore m 0xa8000060 0x1600000#32) 0xa8000064 0#32)
  direct_frame []

def InitCheck (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => Guarded w e sig k a c o ∨ NicBar.Checked w e sig k a c o

structure ReadSequence (w : InitialWorld) (e : PlatformEnv) (b c : PlatformState) : Prop where
  ready : NicBar.Ready w e c
  standby : NicBar.Standby c
  pc : c.cpu.RIP = 0x208cce
  setup : Setup b.cpu.GPR (view c)
  idle : c.nic.dev = {}
  cursor : c.rxCursor = 0
  mac : c.nic.cfg.mac = w.deviceMac
  response : regWord c.nic.cfg c.cpu.external Reg.mmioResp 8 = 0x1600000
  frame : Frame (Preserved w) b.cpu.external c.cpu.external

theorem BeforeBar.programmed (pre : BeforeBar w e b d)
    (out : NicBar.Programmed w e d 0x208cce (NicBar.programResponse d.cpu.external) j c)
    (response : regWord c.nic.cfg c.cpu.external Reg.mmioResp 8 = 0x1600000) :
    ReadSequence w e b c := by
  have hw := pre.ready.cpu.world
  have inputs : Frame Inputs d.cpu.external c.cpu.external := by
    refine Frame.trans ((responseFrame _).mono ?_) (out.frame.mono ?_)
    · intro p hp
      unfold Inputs Workspace InitialArg inData BootPT.area inBSS ModuleInput at hp
      unfold Window
      omega
    · exact fun _ hp => (Inputs.stable hw hp).1
  refine ⟨out.ready,out.standby,out.pc,pre.setup.transfer out.regs inputs,
    by rw [out.nic,pre.cold.idle],out.cursor.trans pre.cold.cursor,
    by rw [out.nic,pre.cold.mac],response,?_⟩
  refine Frame.trans (pre.frame.mono fun _ hp => ⟨hp.1,hp.offSetup⟩) ?_
  refine Frame.trans ((responseFrame _).mono ?_) (out.frame.mono fun _ hp => hp.1.1)
  intro p hp inBar
  apply hp.2.1
  right
  rw [nic_addr hw]
  exact inBar

end Kernel.Proofs.Direct.NicExec
