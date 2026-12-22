import Harness.Proofs.VmTable
import X86Proofs.Instructions.Inc.Generated.M.Triple
import X86Proofs.Instructions.Dec.Generated.M.Triple
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device Pipes Loop Sched SchedVendor X86Proofs.VM
variable {r : KernelRun} {k l n i : Nat} {p q sp ret root w a : Word} {slot : Fin 16}

namespace VmClock

theorem kernelPathsOfTrail {A : Nat → Prop} (paths : kernelPaths slot (M r k))
    (tr : Trail r k l A) (ok : ∀ y, A y → y < 0x1600000) : kernelPaths slot (M r l) := by
  intro b hb
  exact (paths b hb).of_agree fun x hx => tr.high ok x (.inl hx.1)

def pairMask (s : Fin 16) (pte : Word) (y : Nat) :=
  area pte 8 y ∨ area (field s 760) 8 y

structure PageChange (r : KernelRun) (k : Nat) (root pc : Word) (s : Fin 16)
    (pte val count : Word) : Prop extends Walk r k (k+2) root pc (pairMask s pte) where
  entry : D r (k+2) pte 64 = val
  pages : D r (k+2) (field s 760) 64 = count
  paths : kernelPaths s (M r (k+2))
  regs : ∀ j, R r (k+2) j = R r k j
  rd : Backed (M r (k+2)) pte 8

theorem joinChange {v : Word}
    (far : ∀ i < 8, remoteByte (a + num i))
    (first : Write r k root p a v) (paths : kernelPaths slot (M r (k+1)))
    (rd : Backed (M r (k+1)) a 8) (second : Write r (k+1) root q (field slot 760) w) :
    PageChange r k root q slot a v w := by
  have loc := fieldNat slot (j := 760) (by decide)
  have bound : ∀ y, area (field slot 760) 8 y → y < 0x1600000 := by unfold area; omega
  have eq : D r (k+2) a 64 = D r (k+1) a 64 := by
    apply loadEq
    intro i hi
    exact second.trail.high bound _ (far i hi)
  refine ⟨⟨second.atEnd,first.trail.join second.trail⟩,eq.trans first.val,second.val,
    kernelPathsOfTrail paths second.trail bound,(fun j => (second.regs j).trans (first.regs j)),rd.lo,rd.hi,?_⟩
  intro i hi
  change ((M r (k+2))[a + num i]?).isSome = true
  rw [second.trail.high bound _ (far i hi)]
  exact rd.live i hi

theorem countSame {v : Word} (far : ∀ i < 8, remoteByte (a + num i))
    (first : Write r k root p a v) (slot : Fin 16) :
    D r (k+1) (field slot 760) 64 = D r k (field slot 760) 64 := by
  have loc := fieldNat slot (j := 760) (by decide)
  have sep := far 0 (by decide)
  rw [show a + num 0 = a from BitVec.add_zero _] at sep
  unfold remoteByte at sep
  exact first.trail.read _ _ (by omega) (by unfold area; omega)

private theorem incCount (o : Ordinary r) (h : Here r k root 0x20548d)
    (procPtr : R r k 15 = proc slot) :
    Write r k root 0x205494 (field slot 760) (D r k (field slot 760) 64 + 1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := .base 15 (.d32 760)
  have addr : am.addr (stage r k) 0x205494 = field slot 760 := by
    change R r k 15 + 760 = _
    rw [procPtr]
    exact (show ∀ s : Fin 16, proc s + 760 = field s 760 from by decide +kernel) slot
  have wr := h.bank.wr (fieldLoc slot (off := 760) (size := 8) (by decide))
  have out : ∃ t, Store root (stage r k) t 0x205494 (field slot 760) (D r k (field slot 760) 64 + 1) := by
    rw [←addr] at wr ⊢
    let x := am.addr (stage r k) 0x205494
    have load : memLoad (stage r k).external x 64 = D r k x 64 := by
      rw [Backed.load (n := 64) wr.toBacked,stage_ram]
    exact store h.dest 0x205494 (D r k x 64 + 1) wr
      (inc_m64_effect_step_data 0x20548d 0x49 (by decide) am (by decide) rfl rfl)
      (inc_m64_effect_exact_data 0x20548d 0x49 (by decide) am (by decide) rfl rfl)
      ⟨h.dest.pc,wr.valid root,wr.toBacked⟩ (by unfold am; exact bytes20548d)
      ((Lift.applyWrites_mem_external (stage r k) x
        (memLoad (stage r k).external x 64 + 1)).trans (by rw [load]))
      rfl (fun j => by rw [incMEffect_components]; simp)
  obtain ⟨t,st⟩ := out
  have loc := fieldNat slot (j := 760) (by decide)
  exact write o h.bank h.dest.covered st (by omega) (by decide) (by decide)

theorem mapCommit (o : Ordinary r) (h : Here r k root 0x205489)
    (base : IsRoot root) (paths : kernelPaths slot (M r k))
    (lt : i < 16384) (loc : a = Transfer.ptBase slot + num (i*8))
    (addr : R r k 3 + (R r k 14 <<< 3) + 0 = a) (rd : Backed (M r k) a 8)
    (procPtr : R r k 15 = proc slot) :
    PageChange r k root 0x205494 slot a (R r k 12) (D r k (field slot 760) 64 + 1) := by
  obtain ⟨first,tab,live⟩ := installEntry o h base paths lt loc addr rd
  have far := (leafAddress slot (Nat.lt_trans lt (by decide)) a loc).2
  have c := incCount o first.atEnd ((first.regs 15).trans procPtr)
  rw [countSame far first slot] at c
  exact joinChange far first tab live c

private theorem decCount (o : Ordinary r) (h : Here r k root 0x2055e6)
    (procPtr : R r k 7 = proc slot) :
    Write r k root 0x2055ed (field slot 760) (D r k (field slot 760) 64 - 1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  let am : AddrMode := .base 7 (.d32 760)
  have addr : am.addr (stage r k) 0x2055ed = field slot 760 := by
    change R r k 7 + 760 = _
    rw [procPtr]
    exact (show ∀ s : Fin 16, proc s + 760 = field s 760 from by decide +kernel) slot
  have wr := h.bank.wr (fieldLoc slot (off := 760) (size := 8) (by decide))
  have out : ∃ t, Store root (stage r k) t 0x2055ed (field slot 760) (D r k (field slot 760) 64 - 1) := by
    rw [←addr] at wr ⊢
    let x := am.addr (stage r k) 0x2055ed
    have load : memLoad (stage r k).external x 64 = D r k x 64 := by
      rw [Backed.load (n := 64) wr.toBacked,stage_ram]
    exact store h.dest 0x2055ed (D r k x 64 - 1) wr
      (dec_m64_effect_step_data 0x2055e6 0x48 (by decide) am (by decide) rfl rfl)
      (dec_m64_effect_exact_data 0x2055e6 0x48 (by decide) am (by decide) rfl rfl)
      ⟨h.dest.pc,wr.valid root,wr.toBacked⟩ (by unfold am; exact bytes2055e6)
      ((Lift.applyWrites_mem_external (stage r k) x
        (memLoad (stage r k).external x 64 - 1)).trans (by rw [load]))
      rfl (fun j => by rw [decMEffect_components]; simp)
  obtain ⟨t,st⟩ := out
  have loc := fieldNat slot (j := 760) (by decide)
  exact write o h.bank h.dest.covered st (by omega) (by decide) (by decide)

theorem unmapCommit (o : Ordinary r) (h : Here r k root 0x2055de)
    (base : IsRoot root) (paths : kernelPaths slot (M r k))
    (lt : i < 16384) (loc : a = Transfer.ptBase slot + num (i*8))
    (addr : R r k 10 + (R r k 9 <<< 3) + 0 = a) (rd : Backed (M r k) a 8)
    (procPtr : R r k 7 = proc slot) :
    PageChange r k root 0x2055ed slot a 0 (D r k (field slot 760) 64 - 1) := by
  obtain ⟨first,tab,live⟩ := clearEntry o h base paths lt loc addr rd
  have far := (leafAddress slot (Nat.lt_trans lt (by decide)) a loc).2
  have c := decCount o first.atEnd ((first.regs 7).trans procPtr)
  rw [countSame far first slot] at c
  exact joinChange far first tab live c

end VmClock
end JobChannel.HTTPS.Agent.Low
