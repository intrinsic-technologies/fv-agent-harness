import Harness.Proofs.PipeBeforePublication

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

structure Shelter (r : KernelRun) (l u : Nat) : Prop where
  stack : ∀ x : Word, 0x1200000 ≤ x.toNat → x.toNat < 0x1600000 →
    (r.state u).cpu.external[x]? = (r.state l).cpu.external[x]?
  high : Low.Held r l u

theorem Shelter.refl : Shelter r k k := ⟨fun _ _ _ => rfl,.refl⟩

theorem Shelter.trans (a : Shelter r k l) (b : Shelter r l u) : Shelter r k u :=
  ⟨fun x lo hi => (b.stack x lo hi).trans (a.stack x lo hi),b.high.trans a.high⟩

theorem Shelter.plain (s : Low.Still r l u) : Shelter r l u :=
  ⟨fun x _ hi => s.frame x hi,s.high⟩

structure Intact (r : KernelRun) (l u : Nat) : Prop extends Shelter r l u where
  ptr : reg (stage r u) 4 = reg (stage r l) 4

theorem Intact.trans (a : Intact r k l) (b : Intact r l u) : Intact r k u :=
  ⟨a.toShelter.trans b.toShelter,b.ptr.trans a.ptr⟩

theorem Intact.refl : Intact r k k := ⟨.refl,rfl⟩

structure Stored (r : KernelRun) (k : Nat) (root q p : Word) {n : Nat}
    (v : BitVec n) : Prop where
  dest : Reached r (k+1) root q
  regs : ∀ j, reg (stage r (k+1)) j = reg (stage r k) j
  quiet : Low.NoIssue r k
  result : After r k p v
  frame : Intact r k (k+1)

theorem stored {cpu : Low.Cpu} (o : Ordinary r) (covered : r.Covered k)
    (h : @Low.Store (Low.binding r k) root (stage r k) cpu q p _ v) (low : p.toNat + n/8 ≤ 0x1200000) :
    Stored r k root q p v := by
  letI := Low.binding r k
  have eff : Low.EffectAt r k root cpu q p v := h.toWriteEdge
  have step : Low.quietResult r k cpu := eff.processor o.booted
  have keep (j) : reg (stage r (k+1)) j = reg (stage r k) j := by
    rw [step.next o]
    exact h.regs j
  have effect := afterStore o.booted covered eff
  refine ⟨step.atNext o h.ready h.pc covered,keep,eff.noIssue o.booted (by omega),effect,
    ⟨⟨?_,eff.held o covered (by omega)⟩,keep 4⟩⟩
  intro y stack hi
  rw [effect y hi]
  refine memStore_getElem?_of_ne _ _ _ _ ?_
  intro j lt eq
  have addr := small_add (a := p) (i := j) (by omega)
  rw [eq] at addr
  omega

theorem storeCell (o : Ordinary r) (h : Reached r k root 0x2028a2)
    (a : Area (r.state k).cpu.external d)
    (ring : reg (stage r k) 14 = stride d)
    (idx : reg (stage r k) 8 = num i) (hi : i < chunkMax) :
    Stored r k root 0x2028aa (cell d i) ((reg (stage r k) 7).setWidth 8) := by
  letI := Low.binding r k
  obtain ⟨cpu,step⟩ := Low.sendByte h (by rw [ring,idx,Low.cellAt]) (a.stage.cell hi)
  have bd := baseLow d
  have addr := cellVal d hi
  unfold chunkMax at hi
  exact stored o h.covered step (by omega)

theorem storeScratch (o : Ordinary r) (h : Reached r k root 0x202622)
    (a : Area (r.state k).cpu.external d)
    (idx : reg (stage r k) 1 = num i) (hi : i < chunkMax) :
    Stored r k root 0x202628 (scratch i) ((reg (stage r k) 2).setWidth 8) := by
  letI := Low.binding r k
  obtain ⟨cpu,step⟩ := Low.stageByte h (by rw [idx,Low.scratchAt]) (a.stage.scratch hi)
  have addr := scratchVal hi
  unfold chunkMax at hi
  exact stored o h.covered step (by omega)

theorem storeCount (o : Ordinary r) (h : Reached r k root 0x2028b4)
    (a : Area (r.state k).cpu.external d)
    (ptr : reg (stage r k) 0 = base d + 16) :
    Stored r k root 0x2028b6 (base d + 16) (lo (stage r k) 1) := by
  letI := Low.binding r k
  obtain ⟨cpu,step⟩ := Low.sendCount h (by rw [ptr]; exact BitVec.add_zero _) a.stage.count
  have bd := baseLow d
  have addr := countVal d
  exact stored o h.covered step (by omega)

theorem storeHead (o : Ordinary r) (h : Reached r k root 0x20265b)
    (a : Area (r.state k).cpu.external d)
    (ptr : reg (stage r k) 12 = base d + 16) :
    Stored r k root 0x202660 (base d + 12) (lo (stage r k) 0) := by
  letI := Low.binding r k
  obtain ⟨cpu,step⟩ := Low.advanceHead h (by rw [ptr,Low.prevHead]) a.stage.head
  have bd := baseLow d
  have addr := headVal d
  exact stored o h.covered step (by omega)

theorem storeReduced (o : Ordinary r) (h : Reached r k root 0x202660)
    (a : Area (r.state k).cpu.external d)
    (ptr : reg (stage r k) 12 = base d + 16) :
    Stored r k root 0x202664 (base d + 16)
      (memLoad (stage r k).external (base d + 16) 32 - lo (stage r k) 3) := by
  letI := Low.binding r k
  obtain ⟨cpu,step⟩ := Low.reduceCount h (by rw [ptr]; exact BitVec.add_zero _) a.stage.count
  have bd := baseLow d
  have addr := countVal d
  exact stored o h.covered step (by omega)

end JobChannel.HTTPS.Agent.Pipes
