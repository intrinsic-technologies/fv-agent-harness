import Kernel.Proofs.PrepCertSafety
import Kernel.Proofs.PrepRamEncoded
import Kernel.Proofs.PrepRamMov

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {s : GrubBoot.State} {cpu : X86.State Ram} {e : PlatformEnv} {hw : Hardware}
variable {pc : Addr} {op : Form}

theorem Boundary.longEntry {l : Loader} (he : EnvValid c6iMetalLayout e)
    (entry : LongEntry pin l e cpu) (hw : Hardware) : Boundary e hw cpu := by
  refine ⟨PrepRam.long_immutable entry,PrepRam.Core.longEntry he entry hw,?_,?_,?_,?_,?_,?_⟩
  all_goals
    obtain ⟨_,_,_,_,_,_,eq⟩ := entry
    rw [eq]
  · refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,⟨?_⟩,⟨?_⟩,rfl,rfl⟩
    · have tf (x : Addr) : ((x &&& 0x8d5#64) ||| 2#64).extractLsb' 8 1 = 0 := by bv_kernel
      exact tf cpu.RFLAGS
    · have rf (x : Addr) : ((x &&& 0x8d5#64) ||| 2#64).extractLsb' 16 1 = 0 := by bv_kernel
      exact rf cpu.RFLAGS
  · rfl
  · have masked (x : Addr) : ((x &&& 0x8d5#64) ||| 2#64).extractLsb' 9 1 = 0 := by bv_kernel
    exact masked cpu.RFLAGS
  · rfl
  · rfl
  · exact .inl rfl

theorem Boundary.cpuInput (h : Boundary e hw cpu) (p : Pci) (k : Nat)
    (clear : cpu.Current_Event ≠ .NMI_Event) :
    letI : Bindings := GrubBoot.bindings e hw p k
    CpuInput cpu := by
  letI : Bindings := GrubBoot.bindings e hw p k
  have armed := h.armed p k clear
  refine ⟨armed,h.code.codeImage,fun hc => PrepRam.encodedAt (s := cpu) h.code hc,rfl,?_,?_,
    PrepRam.High.mov_m8_r8_step cpu armed⟩
  · intro a n rd
    exact ⟨rd.1,rd.2.1,rd.2.2.1⟩
  · intro a n wr
    exact ⟨wr.1.1,⟨wr.1.2.1,wr.1.2.2.1⟩,wr.2.1,fun p hp => wr.2.2 p (.inr (.inl hp))⟩

theorem Site.move (site : Site pc op) (hb : Boundary e hw s.cpu) (a : Option AsyncSignal)
    (clear : (raiseCpuSignal a s.cpu).Current_Event ≠ .NMI_Event) (ip : s.cpu.RIP = pc)
    (guard : op.guard (project s.cpu)) :
    ∃ t sample, PrepPlan.Move e hw a s t ∧ t.pci = s.pci ∧ Boundary e hw t.cpu ∧
      Allowed (op.eval (project s.cpu) sample).write ∧
      residue t.cpu = op.book (erase (raiseCpuSignal a s.cpu)) ∧
      Realizes (raiseCpuSignal a s.cpu) t.cpu (op.eval (project s.cpu) sample) := by
  letI : Bindings := GrubBoot.bindings e hw s.pci s.index
  have hr := hb.raise a
  have hx := project_raise a s.cpu
  have ip' : (raiseCpuSignal a s.cpu).RIP = pc := (congrArg View.pc hx).trans ip
  have raw := site.checked 0 _ (hr.cpuInput s.pci s.index clear) hr.vmx
    (ip'.symm ▸ site.bytes) (hx.symm ▸ guard)
  rw [hx] at raw
  obtain ⟨hwrt,after,step,book,result⟩ := raw
  have port := result.port
  rw [PrepPlan.raised_trace] at port
  have mv := PrepPlan.Move.noPort (s := s) (after := after) (e := e) (h := hw) (a := a) (site.active ip)
    step port.empty.1 port.empty.2
  exact ⟨_,_,mv,rfl,result.advance hwrt hr,hwrt,book,result⟩

end Kernel.Proofs.Direct.PrepCert
