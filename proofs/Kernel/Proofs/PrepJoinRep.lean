import Kernel.Proofs.PrepJoinEarly
import Kernel.Proofs.PrepNmi
import Kernel.Proofs.EntryRestoreRepPrepBoundary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepJoin.Repeated
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.GrubBoot EntryRestore.Rep.Prep
open PrepNmi (Normal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

structure Progress (w : InitialWorld) (l : Loader) (orig : Ram) (e : PlatformEnv)
    (hw : Hardware) (z : X86.State Unit) (j : BootFill) (start : GrubBoot.State)
    (i : Nat) (s : GrubBoot.State) : Prop where
  boundary : PrepCert.Boundary e hw (Normal s.cpu)
  ctx : PrepNmi.Context j.early (Normal s.cpu)
  safe : PrepPlan.Safe w l orig s
  stable : stablePart (Normal s.cpu) = z
  vector : VectorBound s.cpu
  pci : s.pci = start.pci
  regs : ∀ k : Fin 32, k.val ≠ 1 → k.val ≠ 7 → s.cpu.GPR[k] = start.cpu.GPR[k]
  flags : (Normal s.cpu).RFLAGS = start.cpu.RFLAGS
  present : ∀ p, (peek start.cpu.external p).isSome → (peek s.cpu.external p).isSome
  filled : j.filled i s.cpu.external
  frame : Frame (fun p => ¬ j.area p ∧ ¬ PrepNmi.Scratch j.early p)
    start.cpu.external s.cpu.external

structure Done (w : InitialWorld) (l : Loader) (orig : Ram) (e : PlatformEnv)
    (hw : Hardware) (z : X86.State Unit) (j : BootFill) (start s : GrubBoot.State) : Prop
    extends Progress w l orig e hw z j start j.count s where
  clean : Normal s.cpu = s.cpu
  ip : s.cpu.RIP = j.endPc
  rcx : s.cpu.GPR[1] = 0

variable {w : InitialWorld} {l : Loader} {orig : Ram} {e : PlatformEnv} {hw : Hardware}
variable {z : X86.State Unit} {j : BootFill} {start s t : GrubBoot.State} {i : Nat}

theorem initial (hb : PrepCert.Boundary e hw s.cpu) (ctx : PrepNmi.Context j.early s.cpu)
    (hs : PrepPlan.Safe w l orig s) (hz : stablePart s.cpu = z) (hv : VectorBound s.cpu) :
    Progress w l orig e hw z j s 0 s := by
  have clean : Normal s.cpu = s.cpu := PrepNmi.normal_eq hb.run.repeatClear hb.run.rf.1
  refine ⟨by rwa [clean],by rwa [clean],hs,by rwa [clean],hv,rfl,
    fun _ _ _ => rfl,by rw [clean],fun _ h => h,?_,Frame.refl _⟩
  intro k hk
  simp at hk

theorem Progress.resume (h : Progress w l orig e hw z j start i s) (c : EntryRestore.Rep.Prep.Cursor j i s)
    (canon : afterReturn z = z) (safe : PrepPlan.Safe w l orig t)
    (hb : PrepCert.Boundary e hw (Normal t.cpu)) (ctx : PrepNmi.Context j.early (Normal t.cpu))
    (r : PrepNmi.RestoredRep j.early s t) : Progress w l orig e hw z j start i t := by
  refine ⟨hb,ctx,safe,restored_rep_state r h.stable canon,resumed_vector r.exactCpu h.vector,
    r.pci.trans h.pci,?_,r.flags.trans h.flags,?_,c.resumedFilled r h.filled,
    h.frame.trans (r.frame.mono fun _ hp => hp.2)⟩
  · rw [r.gpr]
    exact h.regs
  · intro p hp
    by_cases hit : PrepNmi.Scratch j.early p
    · exact ctx.backed p hit
    · rw [r.frame p hit]
      exact h.present p hp

theorem Progress.store (h : Progress w l orig e hw z j start i s) (c : EntryRestore.Rep.Prep.Cursor j i s)
    (canon : beforeFetch z = z) (a : Option AsyncSignal) :
    Progress w l orig e hw z j start (i+1) (post j i a s) := by
  refine ⟨c.boundary a h.boundary,c.context a h.ctx,c.safe a h.safe,
    postStable j i a s h.stable canon,postVector j i a s h.vector,h.pci,?_,?_,?_,
    c.progress a h.filled,h.frame.trans ((c.frameArea a).mono fun _ hp => hp.1)⟩
  · intro k nc nd
    rw [c.regs]
    change (Vector.set (Vector.set s.cpu.GPR 7 (j.ptr (i+1))) 1
      (BitVec.ofNat 64 (j.count-(i+1))))[k.val] = start.cpu.GPR[k.val]
    simpa [Ne.symm nc,Ne.symm nd] using h.regs k nc nd
  · change (clearResumeFlag (post j i a s).cpu).RFLAGS = _
    rw [postClear,EntryRestore.Rep.Prep.flags]
    exact h.flags
  · intro p hp
    rw [c.memory]
    exact memStore_isSome _ _ _ _ (h.present p hp)

theorem Progress.finish (h : Progress w l orig e hw z j start i s) (c : EntryRestore.Rep.Prep.Cursor j i s)
    (canon : beforeFetch z = z) (a : Option AsyncSignal) (last : i+1 = j.count) :
    Done w l orig e hw z j start (post j i a s) := by
  have final := h.store c canon a
  rw [last] at final
  refine ⟨final,c.done a last,(c.nextIp a).trans (ite_eq_left last),?_⟩
  rw [c.regs,Vector.getElem_set_self,last,Nat.sub_self]
  rfl

theorem run (he : EnvValid c6iMetalLayout e) (c : EntryRestore.Rep.Prep.Cursor j 0 s)
    (hb : PrepCert.Boundary e hw s.cpu) (ctx : PrepNmi.Context j.early s.cpu)
    (hs : PrepPlan.Safe w l orig s) (hz : stablePart s.cpu = z) (hv : VectorBound s.cpu)
    (fetch : beforeFetch z = z) (ret : afterReturn z = z) :
    Stage e hw (PrepPlan.Safe w l orig) s (Done w l orig e hw z j s) := by
  let I := fun i t => EntryRestore.Rep.Prep.Cursor j i t ∧ Progress w l orig e hw z j s i t
  refine Stage.loop I (fun i => j.count-i) (a := 0) ⟨c,initial hb ctx hs hz hv⟩ ?_
  intro i t cur
  refine Stage.interruptible (I i) cur (fun h => h.2.safe) ?_ ?_
  · rintro u ⟨cu,hu⟩ a clear
    refine ⟨_,cu.move a hu.boundary clear,cu.safe a hu.safe,?_⟩
    rcases Nat.eq_or_lt_of_le cu.left with last | more
    · exact .inl (hu.finish cu fetch a last)
    · exact .inr ⟨i+1,by omega,cu.more a more,hu.store cu fetch a⟩
  · rintro u ⟨cu,hu⟩ a b pending
    obtain ⟨d,v,enter,ok,leave,safe,boundary,context,r,clear⟩ :=
      PrepNmi.roundtripRep he hu.boundary hu.safe hu.ctx (EntryRestore.Rep.Prep.active cu) a b pending
    exact ⟨d,v,enter,ok,leave,⟨cu.resume r,hu.resume cu ret safe boundary context r⟩,clear⟩

theorem Done.backed (h : Done w l orig e hw z j start s) {range : PhysRange}
    (bank : Backed start.cpu.external range) : Backed s.cpu.external range :=
  fun p hp => h.present p (bank p hp)

theorem Done.upper (h : Done w l orig e hw z j start s)
    (high : ∀ k : Fin 32, 16 ≤ k.val → start.cpu.GPR[k] = 0) :
    ∀ k : Fin 32, 16 ≤ k.val → s.cpu.GPR[k] = 0 :=
  fun k hk => (h.regs k (by omega) (by omega)).trans (high k hk)

theorem Done.toEarly (h : Done w l orig e hw z j start s) (early : j.early = true)
    (src : Early.Ready w l orig e hw z start) : Early.Ready w l orig e hw z s := by
  have hb := h.boundary
  have ctx := h.ctx
  have stable := h.stable
  have flags := h.flags
  rw [h.clean] at hb ctx stable flags
  rw [early] at ctx
  exact ⟨hb,ctx,h.safe,stable,src.fetch,src.returned,h.vector,h.pci.trans src.pci,
    h.upper src.upper,h.backed src.bank,by rw [flags]; exact src.df,by rw [flags]; exact src.flags⟩

theorem early (he : EnvValid c6iMetalLayout e) (hs : Early.Ready w l orig e hw z s)
    (c : EntryRestore.Rep.Prep.Cursor j 0 s) (mode : j.early = true) :
    Stage e hw (PrepPlan.Safe w l orig) s (fun t =>
      Early.Ready w l orig e hw z t ∧ t.cpu.RIP = j.endPc ∧ j.filled j.count t.cpu.external ∧
      Frame (fun p => ¬ j.area p ∧ ¬ PrepNmi.Scratch true p) s.cpu.external t.cpu.external) := by
  have ctx : PrepNmi.Context j.early s.cpu := by rw [mode]; exact hs.ctx
  apply (run he c hs.boundary ctx hs.safe hs.stable hs.vector hs.fetch hs.returned).weaken
  intro t h
  have frame := h.frame
  rw [mode] at frame
  exact ⟨h.toEarly mode hs,h.ip,h.filled,frame⟩

theorem stack (he : EnvValid c6iMetalLayout e) (c : EntryRestore.Rep.Prep.Cursor .stack 0 s)
    (hb : PrepCert.Boundary e hw s.cpu) (ctx : PrepNmi.Context false s.cpu)
    (hs : PrepPlan.Safe w l orig s) (hf : Fixed s.cpu) :
    Stage e hw (PrepPlan.Safe w l orig) s
      (Done w l orig e hw (initialized c6iMetalLayout) .stack s) :=
  run he c hb ctx hs hf.eq hf.vector rfl rfl

theorem Done.stackRegs (h : Done w l orig e hw (initialized c6iMetalLayout) .stack start s)
    (c : EntryRestore.Rep.Prep.Cursor .stack 0 start) :
    Fixed s.cpu ∧ s.cpu.GPR[0] = 0 ∧ s.cpu.GPR[2] = start.cpu.GPR[2] ∧
      s.cpu.GPR[4] = start.cpu.GPR[4] := by
  have hz := h.stable
  rw [h.clean] at hz
  have ax := c.val
  change start.cpu.GPR[0].setWidth 64 = 0 at ax
  have zero (v : BitVec 64) (h : v.setWidth 64 = 0) : v = 0 := by
    rwa [BitVec.setWidth_eq] at h
  exact ⟨⟨hz,h.vector⟩,(h.regs 0 (by decide) (by decide)).trans (zero _ ax),
    h.regs 2 (by decide) (by decide),h.regs 4 (by decide) (by decide)⟩

end Kernel.Proofs.Direct.PrepJoin.Repeated
