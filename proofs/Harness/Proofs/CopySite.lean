import Harness.Proofs.CopyABI

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Pipes
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout X86Proofs
open _root_.JobChannel.Harness Harness.Spec.Runtime
open Low (Word)
variable {d e : Pipe} {j : Journal} {r : KernelRun} {k n i t : Nat} {m m' : Ram}
  {p a x : Word} {v : BitVec n}
open Low (stage Reached reg lo num stride Ordinary)
variable {root q : Word} {l u : Nat} {b : UInt8} {data : Bytes}
variable {len : Nat}
open Low (High Cell callee Called AtCall readTarget writeTarget)
variable {proc src dst ret sp high : Word}

structure Kept (r : KernelRun) (k l : Nat) : Prop where
  above : Above (r.state l).cpu.external (r.state k).cpu.external (reg (stage r k) 4)
  ptr : reg (stage r l) 4 = reg (stage r k) 4

theorem Kept.trans (a : Kept r k l) (b : Kept r l u) : Kept r k u :=
  ⟨a.above.trans (a.ptr ▸ b.above),b.ptr.trans a.ptr⟩

theorem Kept.ofIntact (h : Intact r k l) (lo : 0x1200000 ≤ (reg (stage r k) 4).toNat) :
    Kept r k l := ⟨h.above lo,h.ptr⟩

theorem roomBound (h : Cell m (sp - 8)) : 0x1200000 ≤ sp.toNat := by
  have lo := h.lo
  have hi := h.hi
  have addr : (sp - 8 + 8).toNat = (sp-8).toNat + 8 := by
    rw [BitVec.toNat_add,show (8 : Word).toNat = 8 from rfl,Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.sub_add_cancel] at addr
  omega

structure Returned (r : KernelRun) (k l : Nat) (root q : Word) : Prop extends Kept r k l where
  dest : Reached r l root q
  saved : ∀ j, callee j → reg (stage r l) j = reg (stage r k) j
  fault : reg (stage r l) 0 = 0xfffffffffffffff2

theorem backToCaller {entry : Word}
    (a : Called r k n root entry ret proc dst src)
    (b : Back r n l root ret (reg (stage r k) 4 - 8))
    (c : Low.Resumed r l t root q) : Returned r k t root q := by
  have stack := b.stack
  have ptr := b.ptr
  rw [BitVec.sub_add_cancel] at stack ptr
  have final := (c.regs 4 (by decide)).trans ptr
  refine ⟨⟨(Above.trans a.caller stack).trans (.plain c.still.frame),final⟩,c.dest,?_,c.fault⟩
  intro j hj
  by_cases eq : j = 4
  · exact eq.symm ▸ final
  exact (c.regs j hj).trans ((b.keep j hj eq).trans (a.saved j hj eq))

theorem copyToSite
    (o : Ordinary r) (h : Reached r k root 0x202630)
    (room : Cell (r.state k).cpu.external (reg (stage r k) 4 - 8))
    (cap : len ≤ chunkMax)
    (copy : AtCall r (k+5) root 0x205b90 0x202643 (reg (stage r k) 4 - 8)
      (reg (stage r k) 15) (reg (stage r k) 14) 0x629980 (reg (stage r k) 3) →
      ToReturn r (k+5) l root (reg (stage r k) 4 - 8) high len) :
    let rv := reg (stage r l) 0
    Returned r k (l+3) root (readTarget rv) ∧ Over r k (l+3) ∧ k+5 ≤ l ∧
      (rv = 0 → CopyGap r k (l+3) root ∧
        HoldsBytes (r.state (l+3)).cpu.external high (block r k len)) := by
  have a := Low.toCall o h room
  have body := copy a.seen
  have c := Low.readResume o body.dest
  have ret := backToCaller a body.toBack c
  have gap := (a.over.trans body.over).trans (.plain c.still)
  refine ⟨ret,gap,body.over.order,?_⟩
  intro zero
  have h := ret.dest
  rw [zero,show readTarget 0 = 0x20264f by decide] at h
  have ready := (body.done zero).move c.still.high.ram
  rw [a.over.frame.block cap] at ready
  exact ⟨⟨gap,h,ret.saved 12 (by decide),ret.saved 3 (by decide)⟩,ready⟩

theorem copyFromSite
    (o : Ordinary r) (h : Reached r k root 0x202856)
    (room : Cell (r.state k).cpu.external (reg (stage r k) 4 - 8))
    (cap : len ≤ chunkMax)
    (copy : AtCall r (k+3) root 0x205970 0x202863 (reg (stage r k) 4 - 8)
      (reg (stage r k) 7) 0x629980 (reg (stage r k) 2) (reg (stage r k) 3) →
      FromReturn r (k+3) l root (reg (stage r k) 4 - 8) high len) :
    let rv := reg (stage r l) 0
    Returned r k (l+4) root (writeTarget rv) ∧
    FromReturn r (k+3) l root (reg (stage r k) 4 - 8) high len ∧
    Low.Still r l (l+4) ∧
    (rv = 0 → HoldsBytes (r.state k).cpu.external high (block r (l+4) len)) := by
  have a := Low.fromCall o h room
  have body := copy a.seen
  have c := Low.writeResume o body.dest
  refine ⟨backToCaller a body.toBack c,body,c.still,?_⟩
  intro zero
  rw [c.still.frame.block cap]
  exact (body.done zero).move (fun y hi => (a.high.ram y hi).symm)

end JobChannel.HTTPS.Agent.Pipes
