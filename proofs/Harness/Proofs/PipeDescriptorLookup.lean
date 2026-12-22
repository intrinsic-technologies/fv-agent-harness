import Harness.Proofs.TableAccess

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

structure Found (r : KernelRun) (k l : Nat) (root q : Word) (d : Harness.Pipe) (wr : Bool) : Prop where
  dest : Reached r l root q
  still : Still r k l
  number : reg (stage r l) 6 = ordinal d wr
  saved : ∀ j, j ≠ 6 → j ≠ 8 → reg (stage r l) j = reg (stage r k) j

theorem find (o : Ordinary r) (h : Reached r k root (site wr 0x202535 0x20272e))
    (wire : Mapped (r.state k).cpu.external d wr)
    (proc : reg (stage r k) 7 = process d wr) (arg : reg (stage r k) 6 = num (fd d wr).val) :
    Found r k (k+6) root (site wr 0x20255d 0x202756) d wr := by
  obtain ⟨a,fl⟩ := compareFd o h (by cases wr <;> (constructor; decide; decide; kernel_rfl))
  have sm : cc (stage r (k+1)) 7 = false := by
    rw [cc,fl,arg]
    cases d <;> cases wr <;> rfl
  have b := cond8 o a.dest 7 0x16 false sm (by cases wr <;> (constructor; decide; decide; kernel_rfl)) (by cases wr <;> decide)
  have c := tableLoad o b.dest (by cases wr <;> (constructor; decide; decide; kernel_rfl)) (wire.plain (a.still.trans b.still).frame)
    (by rw [b.regs,a.regs,proc]) (by rw [b.regs,a.regs,arg])
  have f := bias o c.dest (by cases wr <;> (constructor; decide; decide; kernel_rfl))
  obtain ⟨g,test⟩ := compareIndex o f.dest (by cases wr <;> (constructor; decide; decide; kernel_rfl))
  have inRange : cc (stage r (k+5)) 3 = true := by
    rw [cc,test,f.val,c.val]
    cases d <;> cases wr <;> rfl
  have z := cond8 o g.dest 3 0x0c true inRange (by cases wr <;> (constructor; decide; decide; kernel_rfl)) (by cases wr <;> decide)
  refine ⟨?_,(a.still.trans b.still).trans
    (c.still.trans (f.still.trans (g.still.trans z.still))),?_,?_⟩
  · cases wr <;> exact z.dest
  · rw [z.regs,g.regs,f.other 6 (by decide),c.val]
  · intro j hn he
    rw [z.regs,g.regs,f.other j he,c.other j hn,b.regs,a.regs]

structure Located (r : KernelRun) (k l : Nat) (root q : Word) (d : Harness.Pipe) (wr : Bool) : Prop where
  dest : Reached r l root q
  still : Still r k l
  addr : reg (stage r l) (fileReg wr) = openAt d wr
  saved : ∀ j, j ≠ 0 → j ≠ 6 → j ≠ 8 → j ≠ fileReg wr → reg (stage r l) j = reg (stage r k) j

theorem locate (o : Ordinary r) (s : Found r k l root (site wr 0x20255d 0x202756) d wr) :
    Located r k (l+7) root (site wr 0x202579 0x202772) d wr := by
  have a := decIndex o s.dest (by cases wr <;> (constructor; decide; decide; kernel_rfl))
  have index : reg (stage r (l+1)) 6 = fileIndex d wr := by rw [a.val,lo,s.number]; rfl
  have b := triple o a.dest (by cases wr <;> (constructor; decide; decide; kernel_rfl))
  have c := fileAddress (wr := wr) (d := d) o b.dest (by cases wr <;> (constructor; decide; decide; kernel_rfl)) (by rw [b.val,index])
  have f := fdMark o c.dest (by cases wr <;> (constructor; decide; decide; kernel_rfl))
  have one : reg (stage r (l+4)) 6 = 1 := by
    rw [f.val,c.other 6 (by cases wr <;> decide),b.other 6 (by decide),index]
    cases d <;> cases wr <;> rfl
  have g := clearResult o f.dest (by cases wr <;> (constructor; decide; decide; kernel_rfl))
  obtain ⟨i,flag⟩ := marked o g.dest (by cases wr <;> (constructor; decide; decide; kernel_rfl)) ((g.other 6 (by decide)).trans one)
  have z := cond32 o i.dest 4 (if wr then 0x147 else 0x10d) false flag
    (by cases wr <;> (constructor; decide; decide; kernel_rfl)) (by cases wr <;> decide)
  refine ⟨?_,s.still.trans ((a.still.trans (b.still.trans c.still)).trans
    (f.still.trans (g.still.trans (i.still.trans z.still)))),?_,?_⟩
  · cases wr <;> exact z.dest
  · rw [z.regs,i.regs,g.other _ (by cases wr <;> decide),f.other _ (by cases wr <;> decide),c.val]
  · intro j e0 e6 e8 ptr
    rw [z.regs,i.regs,g.other _ e0,f.other _ e6,c.other _ ptr,b.other _ e0,a.other _ e6,
      s.saved _ e6 e8]

def amount (x : Word) := min x.toNat 4096

theorem sizeBound (o : Ordinary r) (h : Reached r k root (site wr 0x202579 0x202772)) :
    Reached r (k+3) root (site wr 0x202589 0x202782) ∧
    Still r k (k+3) ∧ reg (stage r (k+3)) 3 = num (amount (reg (stage r k) 1)) ∧
    ∀ j, j ≠ 3 → reg (stage r (k+3)) j = reg (stage r k) j := by
  obtain ⟨a,flags1⟩ := compareSize o h (by cases wr <;> (constructor; decide; decide; kernel_rfl))
  obtain ⟨b,flags2⟩ := maxSize o a.dest (by cases wr <;> (constructor; decide; decide; kernel_rfl))
  have c := capSize o b.dest (by cases wr <;> (constructor; decide; decide; kernel_rfl))
  refine ⟨?_,a.still.trans (b.still.trans c.still),?_,?_⟩
  · cases wr <;> exact c.dest
  · rw [c.val,cc,flags2,flags1,condHolds_2,Refine.cmpSpec_CF,b.val,b.other 1 (by decide),a.regs]
    apply BitVec.eq_of_toNat_eq
    rw [num_small (i := amount _) (by unfold amount; omega)]
    change (if decide ((reg (stage r k) 1).toNat < 4096) then reg (stage r k) 1 else (4096 : Word)).toNat = _
    unfold amount
    split <;> rename_i cond <;> simp only [decide_eq_true_eq] at cond
    · omega
    · change 4096 = _
      omega
  · intro j ne
    rw [c.other _ ne,b.other _ ne,a.regs]

end JobChannel.HTTPS.Agent.Low
