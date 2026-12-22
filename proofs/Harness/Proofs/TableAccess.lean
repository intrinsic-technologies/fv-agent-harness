import Harness.Proofs.PipeDescriptorSteps

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}

open Pipes Loop
variable {u l : Nat} {w : Word} {mem mem' : Ram}
variable {d : Harness.Pipe} {wr : Bool} {entry depth : Nat} {ret : Word}

structure Mapped (mem : Ram) (d : Harness.Pipe) (wr : Bool) : Prop extends Routed mem d wr where
  slot : Backed mem (descriptorAt d wr) 2
  kindBytes : Backed mem (openAt d wr + 4) 4
  linkBytes : Backed mem (openAt d wr + 8) 4
  peer : Backed mem (base d + (if wr then 4 else 8)) 4

theorem Backed.frame (s : Backed mem a n) (top : a.toNat+n ≤ 0x220000)
    (same : ∀ y : Word, y.toNat < 0x220000 → mem'[y]? = mem[y]?) : Backed mem' a n := by
  refine ⟨s.lo,s.hi,?_⟩
  intro j hj
  rw [same _ (by rw [s.addr hj]; omega)]
  exact s.live j hj

theorem Mapped.move (s : Mapped mem d wr)
    (same : ∀ y : Word, y.toNat < 0x220000 → mem'[y]? = mem[y]?) : Mapped mem' d wr := by
  obtain ⟨_,addr⟩ := descriptor_bound d wr
  obtain ⟨_,a,_,b⟩ := open_bound d wr
  refine ⟨s.toRouted.move same,s.slot.frame (by omega) same,s.kindBytes.frame a same,
    s.linkBytes.frame b same,s.peer.frame ?_ same⟩
  cases d <;> cases wr <;> decide

theorem Mapped.over (s : Mapped mem d wr) (eq : Static mem' mem) : Mapped mem' d wr :=
  s.move fun x lo => eq _ (by omega)

theorem Mapped.plain (s : Mapped mem d wr) (eq : Below mem' mem) : Mapped mem' d wr :=
  s.move fun x lo => eq _ (by omega)

theorem Backed.busData (h : Backed (r.state k).cpu.external a n) :
    Backed (stage r k).external.ram a n := by rwa [stage_ram]

theorem tableLoad (o : Ordinary r) (h : Reached r k root p)
    (part : Slice p [0x0f,0xb7,0xb4,0xb7,0x08,0x03,0,0])
    (wire : Mapped (r.state k).cpu.external d wr)
    (proc : reg (stage r k) 7 = process d wr) (arg : reg (stage r k) 6 = num (fd d wr).val) :
    Changed r k root (p+8) 6 (ordinal d wr) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have addr : reg (stage r k) 7 + (reg (stage r k) 6 <<< 2) + 0x308 = descriptorAt d wr := by
    rw [proc,arg]
    cases d <;> cases wr <;> rfl
  have rd := wire.slot.busData
  rw [←addr] at rd
  obtain ⟨t,step,e⟩ := plain h (p+8)
    (movzx_r32_m16_effect_step_data p 6 (.sib 7 (some 6) 2 (.d32 0x308)) (by decide) rfl rfl)
    (movzx_r32_m16_effect_exact_data p 6 (.sib 7 (some 6) 2 (.d32 0x308)) (by decide) rfl rfl)
    ⟨h.pc,rd.limit,rd⟩ part rfl rfl
  have val : reg t 6 =
      (memLoad (stage r k).external (reg (stage r k) 7 + (reg (stage r k) 6 <<< 2) + 0x308) 16).setWidth 64 :=
    e.writes
  rw [Backed.load (n := 16) rd,addr,stage_ram,wire.half] at val
  refine Fetched.change step o val ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

def fileReg (wr : Bool) : BitVec 5 := if wr then 14 else 12
def fileIndex (d : Harness.Pipe) (wr : Bool) : Word := ((ordinal d wr).setWidth 32 - 1).setWidth 64

theorem fileAddress (o : Ordinary r) (h : Reached r k root p)
    (part : Slice p (0x4c :: 0x8d ::
      (AddrMode.abs (some 0) 3 0x211d60).modrm (if wr then 6 else 4) ::
      (AddrMode.abs (some 0) 3 0x211d60).tail))
    (val : reg (stage r k) 0 = fileIndex d wr + (fileIndex d wr <<< 1) + 0) :
    Changed r k root (p+8) (fileReg wr) (openAt d wr) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let target : BitVec 3 := if wr then 6 else 4
  let mode : AddrMode := .abs (some 0) 3 0x211d60
  obtain ⟨t,step,e⟩ := plain h (p+8)
    (lea_r64_effect_step p 0x4c (by decide) target mode (by unfold mode; decide) rfl rfl)
    (lea_r64_effect_exact p 0x4c (by decide) target mode (by unfold mode; decide) rfl rfl)
    h.pc part rfl rfl
  have v : reg t (gprNumber 0 1 target) = (reg (stage r k) 0 <<< 3) + 0x211d60 := e.writes
  have eq : gprNumber 0 1 target = fileReg wr := by unfold target; cases wr <;> rfl
  rw [eq,val] at v
  refine Fetched.change step o (v.trans (by cases d <;> cases wr <;> rfl)) ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by
    change _ ∉ [Component.reg (gprNumber 0 1 target),.rip]
    rw [eq]
    simp; exact ne) rfl

theorem marked (o : Ordinary r) (h : Reached r k root p)
    (part : Slice p [0x40,0x84,0xf6]) (val : reg (stage r k) 6 = 1) :
    Retained r k root (p+3) ∧ cc (stage r (k+1)) 4 = false := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (test_r8_r8_rex_effect_step p 0x40 0xf6 (by decide) rfl)
    (test_r8_r8_rex_effect_exact p 0x40 0xf6 (by decide) rfl)
    h.pc part rfl rfl
  have z : (flags t).ZF = (((reg (stage r k) 6).setWidth 8 &&& (reg (stage r k) 6).setWidth 8) == 0) :=
    e.flags.2.2.2.1
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change cc t 4 = _
  rw [cc,condHolds_4,z,val]
  rfl

end JobChannel.HTTPS.Agent.Low
