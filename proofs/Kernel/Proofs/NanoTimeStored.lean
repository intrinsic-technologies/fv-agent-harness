import Kernel.Proofs.NanoTimeSchedule

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Direct.Schedule (procTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {model : PlatformState}
variable {i j k l a : Nat} {u : Fin 16} {s : TraceStates} {ip id va value : Addr}
variable {m n r : Ram} {x y z : View} {J : Addr → UInt8 → Prop}

theorem Timespec.frame (data : Timespec e k a u id va m) (tree : UserState.Tree m u)
    (tables : Frame BootPT.area m n) (slot : Frame (c6iMetalLayout.slotRange u).contains m n) :
    Timespec e k a u id va n := by
  intro d hd
  obtain ⟨p,addr,byte⟩ := data d hd
  refine ⟨p,?_,(slot p (userByteAddress_in_slot addr)).trans byte⟩
  have pages : Frame (c6iMetalLayout.slotTables u).contains m n :=
    tables.mono fun _ hp => (UserState.PageReads.slot hp).1
  have walk : walkUserVa n (c6iMetalLayout.slotPml4 u) (va.toNat+d) =
      walkUserVa m (c6iMetalLayout.slotPml4 u) (va.toNat+d) :=
    tree.holds.walk_frame pages _ _ _ _
  unfold userByteAddress
  rw [walk]
  exact addr

theorem Stored.tables (out : Stored s j u ip z y) : Frame BootPT.area z.ram y.ram := by
  apply out.frame.mono
  intro p hp
  refine ⟨Direct.Inputs.tables hp,?_⟩
  rw [SysTransition.rax_nat]
  unfold BootPT.area at hp
  unfold Window
  omega

theorem Stored.sessionFrame (out : Stored s j u ip z y) :
    Frame ColdGuard.SessionByte z.ram y.ram := by
  apply out.frame.mono
  intro p hp
  refine ⟨hp.inputs,?_⟩
  rw [SysTransition.rax_nat]
  unfold ColdGuard.SessionByte Window at hp
  unfold Window
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem Stored.clock (out : Stored (traceWith e sig model) j u ip z y)
    (reply : Response J w e sig model i j k l u ip x z) :
    ClockBase e sig model k y.ram := by
  apply reply.base.frame
  apply out.sessionFrame.mono
  intro p hp
  unfold clockBytes Window at hp
  unfold ColdGuard.SessionByte Window
  omega

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
