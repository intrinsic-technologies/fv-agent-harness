import Harness.Proofs.Virtual.Cache
import Harness.Proofs.Virtual.Data
import Harness.Proofs.Virtual.Install

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Startup.Virtual
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Kernel.Spec.Layout
open JobChannel.Startup.RingThree JobChannel.Startup.Window
open X86.Machine.Bindings.PhysicalAccess
variable {a : Home} {live : Present}

open Harness.Proofs.KernelSupport.PagingFixture (platform seed)
local instance : Bindings := platform

abbrev Registers := Vector Address 16

def initial (a : Home) (live : Present) (m : Ram) (regs : Registers) (ip : Address) :
    Cpu a live :=
  Profile.initialState .user (fun _ => false) (virtual a live (install a live m))
    regs ip default (view a live).cr3 0

variable {m : Ram} {ip : Address} {regs : Registers}

theorem controls : Controls (view a live) (hardware (initial a live m regs ip)) := by
  refine ⟨⟨flatCode64_userCodeSegment,?_,?_,?_,?_⟩,
    ?_,?_,rfl,rfl,?_,?_,by kernel_rfl,rfl,?_,?_⟩
  · constructor <;> rfl
  · constructor <;> kernel_rfl
  · constructor <;> rfl
  · rfl
  · constructor <;> first | rfl | kernel_rfl | (constructor <;> kernel_rfl)
  · constructor <;> exact ⟨false,by unfold Prelude.ReportsCPUFeature; kernel_rfl⟩
  · change Prelude.SupportedIntegerCR0 0x80010011#64
    repeat constructor
  · change Prelude.SupportedIntegerCR4 0x20#64
    repeat constructor
  · rw [show platform.processor.config.Max_Physical_Address = 52 by kernel_rfl]
    decide
  · intro pa
    rfl

theorem write_back_at (va pa : Address) (map : (view a live).vaToPa va = some pa)
    (pat : BitVec 3) :
    (Get_Memory_Type pa pat).run (hardware (initial a live m regs ip)) =
      (.ok .Memory_Type_Write_Back,hardware (initial a live m regs ip)) := by
  have top := (translates.mp map).1.2.1
  have := limits
  have := a.small
  have atByte := (exact_address map).1
  have fixed : SameControls seed (hardware (initial a live m regs ip)) := by
    constructor <;> rfl
  exact (getMemoryType_readOnly pa pat).run_of_related fixed
    (congrArg Prod.fst (write_back pa (by omega) pat))

theorem window_ready : Window.Ready a live (hardware (initial a live m regs ip)) := by
  refine ⟨(sparse a live m).toImage,?_,controls,fun va pa h => write_back_at va pa h 0⟩
  exact Nat.le_trans (Nat.mul_le_mul_right 4096 a.small)
    (show 2^36 * 4096 ≤ 2^physicalBits by rw [show physicalBits = 52 by kernel_rfl]; decide)

theorem fresh : Ok (initial a live m regs ip) := by
  refine ⟨window_ready,⟨rfl,rfl,?_,?_,fun va pa h pat => ⟨_,write_back_at va pa h pat⟩⟩,
    ?_,?_,?_,rfl,by kernel_rfl,sparse a live m⟩
  · unfold Prelude.ReportsCPUFeature
    kernel_rfl
  · unfold Prelude.ReportsCPUFeature
    kernel_rfl
  · unfold Prelude.ReportsCPUFeature
    kernel_rfl
  · unfold Prelude.ReportsCPUFeature
    kernel_rfl
  · intro f
    cases f <;> exact ⟨rfl,rfl⟩

theorem initial_ready (a : Home) (live : Present) (m : Ram) (regs : Registers) (ip : Address) :
    ReadyToStep (initial a live m regs ip) := by
  have h := (controls (a := a) (live := live) (m := m) (regs := regs) (ip := ip)).cpu
  refine ⟨⟨h.cs,h.efer,h.cr4,h.debug,h.aet⟩,?_,?_,fresh⟩
  · constructor <;> first | rfl | kernel_rfl | (constructor <;> kernel_rfl)
  · constructor <;> exact ⟨false,by unfold Prelude.ReportsCPUFeature; kernel_rfl⟩

end JobChannel.Startup.Virtual
