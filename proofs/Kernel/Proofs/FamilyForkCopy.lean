import Kernel.Proofs.FamilyForkTrack
import Kernel.Proofs.UserImageRunPublicPage
import Kernel.Proofs.UserImageRunStable
import Kernel.Proofs.HighCertRanges

namespace Kernel.Proofs.Direct.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap Kernel.Spec.World
open HighCert (FTrack)
open UserRun (SlotBacked)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {world : InitialWorld} {D : Addr → Prop} {C : Prop}

theorem slot_off {s : Fin 16} {p : Addr} (ne : s ≠ 0)
    (h : (c6iMetalLayout.slotRange s).contains p) :
    ¬ Kernel.Spec.PageTable.privatePage.contains p := by
  intro hit
  have dj := Kernel.Spec.PageTable.privatePage_layout.2.2.2 s ne
  unfold PhysRange.disjoint at dj
  unfold PhysRange.contains at h hit
  omega

namespace Page
variable {s ret dst d src a : Addr} {x y : View} {i : Nat} {J : Addr → UInt8 → Prop}

theorem cycle_fork (h : Caller s ret dst d src a x)
    (source : HighCert.OffKey world a 4096) (dest : HighCert.OffKey world d 4096)
    (sourceOff : C → ∀ k, k < 4096 → ¬ Kernel.Spec.PageTable.privatePage.contains (a + bump k))
    (destOff : C → ∀ k, k < 4096 → ¬ Kernel.Spec.PageTable.privatePage.contains (d + bump k))
    (log : ∀ k, k < 4096 → ∀ v, peek x.ram (a + bump k) = some v → J (d + bump k) v)
    (hi : i < 512) (l : Loop s dst d src a x i y) : FTrack world C D J 5 y (Loop s dst d src a x (i+1)) := by
  have pc : y.pc = 0x206fd0 := l.pc.trans (by simp [next,Nat.ne_of_lt hi])
  have rd : HighCert.Read y.ram (offset src i) (offset a i) 8 :=
    ⟨.inl (h.source.sub (8*i) 8 (by omega)), fun j hj => (l.backed h hi j hj).1⟩
  have wr : HighCert.Store y.ram (offset dst i) (offset d i) 8 :=
    ⟨.inl (h.dest.sub (8*i) 8 (by omega)), fun j hj => (l.backed h hi j hj).2⟩
  apply FTrack.atPc pc
  refine FTrack.memory (HighCert.ip206fd0 _ (off_dma h.source hi))
    (HighCert.Form.load64_public _ _ _ (source.sub (8*i) 8 (by omega)))
    (fun hc _ => SlotModel.SysTransition.load64_private _ _ _ _ _ fun j hj => by
      rw [offset_add]; exact sourceOff hc (8*i+j) (by omega)) rfl ?_ ?_ fun _ => ?_
  · change HighCert.Read y.ram (y.regs[0] + (y.regs[2] <<< 3) + 0#64) (offset a i) 8
    rw [l.source,l.index,scaled,BitVec.add_zero]
    exact rd
  · intro _ _ _ mem
    exact False.elim (List.not_mem_nil mem)
  refine FTrack.memory (HighCert.ip206fd4 _ (off_dma h.dest hi))
    (HighCert.Form.store64_public _ _ _ (dest.sub (8*i) 8 (by omega)))
    (fun hc _ => SlotModel.SysTransition.store64_private _ _ _ _ _ fun j hj => by
      rw [offset_add]; exact destOff hc (8*i+j) (by omega)) rfl ?_ ?_ fun _ => ?_
  all_goals simp only [HighCert.Form.store64,HighCert.Form.load64]
  all_goals direct_wide
  · rw [l.dest,l.index,scaled]
    exact wr
  · intro _ p v mem _
    change (p,v) ∈ (Write.store (offset d i) (memLoad y.ram (offset a i) 64)).journal at mem
    obtain ⟨k,hk,rfl,eq⟩ := l.log h hi mem
    exact log k hk _ eq
  apply FTrack.ofDirect
  change Cert 3 ⟨0x206fd8, Vector.set y.regs 6 (memLoad y.ram (offset a i) 64),
    y.flags,write d a i y.ram⟩ _
  apply l.tail h hi rfl _ rfl
  intro j hj free
  have ne : 6 ≠ j := fun e => free (by simp [e])
  simp [ne]

theorem kcopy_page_fork (h : Caller s ret dst d src a x)
    (source : HighCert.OffKey world a 4096) (dest : HighCert.OffKey world d 4096)
    (sourceOff : C → ∀ k, k < 4096 → ¬ Kernel.Spec.PageTable.privatePage.contains (a + bump k))
    (destOff : C → ∀ k, k < 4096 → ¬ Kernel.Spec.PageTable.privatePage.contains (d + bump k))
    (log : ∀ k, k < 4096 → ∀ v, peek x.ram (a + bump k) = some v → J (d + bump k) v) :
    FTrack world C D J 2577 x (Post s ret d a x) := by
  refine (FTrack.ofDirect (enter h)).bind (k := 2562) fun y entry => ?_
  have body : FTrack world C D J (5*512) y (Loop s dst d src a x 512) :=
    FTrack.iterate (Loop s dst d src a x) (fun hi => cycle_fork h source dest sourceOff destOff log hi) 512 rfl entry.start
  exact body.bind (k := 2) fun _ l => FTrack.ofDirect (restore h l)

end Page

variable {s d : Fin 16} {x y : View} {ret a b : Addr} {i j : Nat} {m : Ram}

theorem Invoked.copy_fork (h : Invoked ret b a x y) (hw : valid world) (target : ret.toNat < 2^30)
    (src : Slice s a 4096) (dst : Slice d b 4096) (ne : s ≠ d) (dz : d ≠ 0)
    (parent : SlotBacked x.ram s) (child : SlotBacked x.ram d) :
    FTrack world (s ≠ 0) D (journal d) 2577 y (Returned ret b a x) := by
  have caller : Page.Caller 0x123fe50#64 ret (HighCopy.kva b) b (HighCopy.kva a) a y := by
    refine ⟨h.pc,h.sp,h.dst,h.src,dst.high,src.high,src.separate dst ne,
      by direct_bounds,target,?_,?_⟩
    · rw [h.mem]
      exact word64_at _ _ _
    · intro j hj
      rw [h.high (a+bump j) (src.high.byte hj).1,h.high (b+bump j) (dst.high.byte hj).1]
      exact ⟨parent _ (src.byte hj),child _ (dst.byte hj)⟩
  refine (Page.kcopy_page_fork caller (J := journal d) (D := D)
    (Direct.HighCert.safeSlot hw src.lo src.hi).offKey
    (Direct.HighCert.safeSlot hw dst.lo dst.hi).offKey
    (fun hc _ hk => slot_off hc (src.byte hk))
    (fun _ _ hk => slot_off dz (dst.byte hk))
    (fun _ hj _ _ => dst.byte hj)).weaken fun z q => ?_
  refine ⟨q.pc,q.sp,(h.regs.mono ?_).trans (q.regs.mono ?_),⟨?_,?_⟩⟩
  · simp
  · simp
  · intro j hj
    exact (q.copied j hj).trans (h.high _ (src.high.byte hj).1)
  · refine Frame.trans ?_ (q.frame.mono ?_)
    · rw [h.mem]
      exact Frame.afterWrite _ _ _ (Frame.refl _) (by decide)
        fun _ hp lo hi => hp.1 (by simp only [BitVec.reduceToNat] at lo hi; unfold Window; omega)
    · intro p hp
      exact ⟨hp.2,fun hit => hp.1 (by simp only [Window,BitVec.reduceToNat] at hit ⊢; omega)⟩

theorem SmallRegs.copy_fork (r : SmallRegs s d i x) (hw : valid world) (hi : i < 16384)
    (pc : x.pc = 0x20bc86) (word : x.regs[6] = small s i ||| 0x67#64)
    (ne : s ≠ d) (dz : d ≠ 0) (parent : SlotBacked x.ram s) (child : SlotBacked x.ram d) :
    FTrack world (s ≠ 0) D (journal d) 2585 x (fun y =>
      y.pc = 0x20bc60 ∧ SmallRegs s d i y ∧ ∃ m,
        Transfer (small d i) (small s i) 4096 x.ram m ∧ y.ram = publishSmall m d i) := by
  refine (FTrack.ofDirect (r.call hi pc word)).bind (k := 2581) fun _ invoked => ?_
  refine (invoked.copy_fork hw (by decide) (small_slice s hi) (small_slice d hi) ne dz parent child).bind
    (k := 4) fun y ret => ?_
  exact FTrack.ofDirect (((r.returned ret).publish hi ret.pc).weaken fun _ post =>
    ⟨post.1,post.2.1,y.ram,ret.transfer,post.2.2⟩)

theorem SmallLoop.mapped_fork (h : SmallLoop s d x i y) (hw : valid world) (ne : s ≠ d) (dz : d ≠ 0) (hi : i < 16384)
    (parent : SlotBacked x.ram s) (word : WordAt x.ram (flat s 3 i) (small s i ||| 0x67#64)) :
    FTrack world (s ≠ 0) D (journal d) 2593 y (SmallLoop s d x (i+1)) := by
  let l : LeafPos := ⟨false,i,hi⟩
  have pc : y.pc = 0x20bc73 := h.pc.trans (by simp [smallPc,Nat.ne_of_lt hi])
  have w := h.progress.read ne l word
  have test := h.toSmallRegs.test ne hi pc w 0x20bc86
    (fun af => ite_eq_right (by rw [small_set]; decide))
  refine (FTrack.ofDirect test).bind (k := 2589) ?_
  rintro z ⟨ip,regs,arg,ram⟩
  have cleared : Progress s d x (savedSmall s d x) l.rank z.ram := by
    rw [ram]
    exact Progress.clear (l := l) h.progress
  refine (regs.copy_fork hw hi ip arg ne dz (parent.frame (cleared.source ne)) cleared.backed).bind
    (k := 4) ?_
  rintro t ⟨ip',regs',m,copy,mem⟩
  apply FTrack.ofDirect
  apply SmallLoop.tail hi regs' ip'
  rw [mem]
  exact Progress.install (l := l) cleared ne (small_slice s hi) (small_slice d hi)
    parent word copy (fun tree => small_install tree hi)

theorem Chunks.cycle_fork (hw : valid world) (ne : s ≠ d) (dz : d ≠ 0) (src : Slice s (large s i) 0x200000)
    (dst : Slice d (large d i) 0x200000)
    (parent : SlotBacked x.ram s) (child : SlotBacked x.ram d)
    (hj : j < 512) (h : Chunks s d i x j y) :
    FTrack world (s ≠ 0) D (journal d) 2584 y (Chunks s d i x (j+1)) := by
  have pc : y.pc = 0x20bd40 := h.pc.trans (by simp [chunkPc,Nat.ne_of_lt hj])
  have sa : Slice s (large s i) (4096*j) := ⟨src.lo,by have := src.hi; omega⟩
  have db : Slice d (large d i) (4096*j) := ⟨dst.lo,by have := dst.hi; omega⟩
  have ps := parent.frame (h.copied.source ne db)
  have pd := h.copied.backed sa parent child
  refine (FTrack.ofDirect (h.toChunkRegs.call pc)).bind (k := 2581) fun _ call => ?_
  refine (call.copy_fork hw (by decide) (src.sub (4096*j) 4096 (by omega))
    (dst.sub (4096*j) 4096 (by omega)) ne dz ps pd).bind (k := 4) fun z post => ?_
  apply FTrack.ofDirect
  apply (h.toChunkRegs.returned post).tail post.pc hj
  rw [Nat.mul_succ]
  exact h.copied.append post.transfer ne (src.prefix (by omega)) (dst.prefix (by omega))

theorem copy_chunks_fork (hw : valid world) (ne : s ≠ d) (dz : d ≠ 0) (hs : i < hugePages s) (hd : i < hugePages d)
    (parent : SlotBacked x.ram s) (child : SlotBacked x.ram d)
    (pc : x.pc = 0x20bd40) (r : ChunkRegs s d i 0 x) :
    FTrack world (s ≠ 0) D (journal d) (2584*512) x (Chunks s d i x 512) :=
  FTrack.iterate (Chunks s d i x)
    (fun hj => Chunks.cycle_fork (D := D) hw ne dz (large_slice s hs) (large_slice d hd) parent child hj)
    (i := 0) 512 rfl ⟨r,pc,Transfer.empty _ _ _⟩

theorem LargeRegs.copy_fork (r : LargeRegs s d i x) (hw : valid world) (hs : i < hugePages s) (hd : i < hugePages d)
    (pc : x.pc = 0x20bd1a) (word : x.regs[15] = large s i ||| 0xe7#64)
    (w : LargeWords s d x.ram) (ne : s ≠ d) (dz : d ≠ 0)
    (parent : SlotBacked x.ram s) (child : SlotBacked x.ram d) :
    FTrack world (s ≠ 0) D (journal d) hugeCost x (fun y =>
      y.pc = 0x20bcf0 ∧ LargeRegs s d i y ∧ ∃ m,
        Transfer (large d i) (large s i) 0x200000 x.ram m ∧ y.ram = publishLarge m d i) := by
  refine (FTrack.ofDirect (r.prepare hs pc word w)).bind (k := 2584*512 + 6) ?_
  rintro z ⟨ip,regs,ram⟩
  refine (copy_chunks_fork (D := D) hw ne dz hs hd (ram.symm ▸ parent) (ram.symm ▸ child) ip regs).bind
    (k := 6) fun t post => ?_
  have restored := post.words hd (ram.symm ▸ w)
  have copy := post.copied
  rw [ram] at copy
  have bound := Nat.lt_of_lt_of_le hd (hugePages_bound d)
  exact FTrack.ofDirect ((post.toChunkRegs.publish bound post.pc restored).weaken fun _ q =>
    ⟨q.1,q.2.1,t.ram,copy,q.2.2⟩)

theorem LargeLoop.mapped_fork (h : LargeLoop s d x i y) (hw : valid world) (ne : s ≠ d) (dz : d ≠ 0)
    (hs : i < hugePages s) (hd : i < hugePages d) (parent : SlotBacked x.ram s)
    (word : WordAt x.ram (flat s 35 i) (large s i ||| 0xe7#64)) :
    FTrack world (s ≠ 0) D (journal d) presentCost y (LargeLoop s d x (i+1)) := by
  have hi := Nat.lt_of_lt_of_le hs (hugePages_bound s)
  let l : LeafPos := ⟨true,i,hi⟩
  have pc : y.pc = 0x20bd03 := h.pc.trans (by simp [largePc,Nat.ne_of_lt hi])
  obtain ⟨m,words,p⟩ := h.current
  refine (FTrack.ofDirect (h.toLargeRegs.guard hi pc)).bind (k := 3 + (hugeCost + 4)) ?_
  rintro z ⟨ip,regs,ram⟩
  rw [ite_eq_left hs] at ip
  have cleared : Progress s d x m l.rank z.ram := by
    rw [ram]
    exact Progress.clear (l := l) p
  have w := cleared.read ne l word
  have test := regs.test hs ip w 0x20bd1a
    (fun af => ite_eq_right (by rw [large_set]; decide))
  refine (FTrack.ofDirect test).bind (k := hugeCost + 4) ?_
  rintro q ⟨pc',regs',arg,mem⟩
  have cur : Progress s d x m l.rank q.ram := by rw [mem]; exact cleared
  refine (regs'.copy_fork hw hs hd pc' arg (words.frame cur.stack) ne dz
    (parent.frame (cur.source ne)) cur.backed).bind (k := 4) ?_
  rintro t ⟨ip',after,r,copy,store⟩
  apply FTrack.ofDirect
  apply LargeLoop.tail hi after ip' words
  rw [store]
  exact Progress.install (l := l) cur ne (large_slice s hs) (large_slice d hd)
    parent word copy (fun tree => large_install tree hd)

theorem small_loop_fork (hw : valid world) (tree : UserState.Tree m s) (ne : s ≠ d) (dz : d ≠ 0)
    (left : Nat) (count : i+left = 16384) :
    ∃ n, ∀ x y : View, Frame (SlotInit.pages s) m x.ram → SlotBacked x.ram s → SmallLoop s d x i y →
      FTrack world (s ≠ 0) D (journal d) n y (SmallLoop s d x 16384) := by
  induction left generalizing i with
  | zero =>
    have eq : i = 16384 := by omega
    subst i
    exact ⟨0,fun _ _ _ _ h => .done h⟩
  | succ k ih =>
    have hi : i < 16384 := by omega
    obtain ⟨n,next⟩ := ih (i := i+1) (by omega)
    have pos := flat_inside s (.inl rfl) hi
    rcases small_leaf tree hi with zero | word
    · exact ⟨8+n,fun x _ eq parent h =>
        (FTrack.ofDirect (h.hole ne hi (zero.frame eq pos.byte))).bind fun z => next x z eq parent⟩
    · exact ⟨2593+n,fun x _ eq parent h =>
        (h.mapped_fork hw ne dz hi parent (WordAt.frame word eq pos.byte)).bind fun z => next x z eq parent⟩

theorem large_loop_fork (hw : valid world) (tree : UserState.Tree m s) (ne : s ≠ d) (dz : d ≠ 0)
    (fit : Fits m s d)
    (left : Nat) (count : i+left = 16384) :
    ∃ n, ∀ x y : View, Frame (SlotInit.pages s) m x.ram → SlotBacked x.ram s → LargeLoop s d x i y →
      FTrack world (s ≠ 0) D (journal d) n y (LargeLoop s d x 16384) := by
  induction left generalizing i with
  | zero =>
    have eq : i = 16384 := by omega
    subst i
    exact ⟨0,fun _ _ _ _ q => .done q⟩
  | succ k ih =>
    have hi : i < 16384 := by omega
    obtain ⟨n,next⟩ := ih (i := i+1) (by omega)
    have pos := flat_inside s (.inr rfl) hi
    rcases large_leaf tree hi with zero | ⟨hs,word⟩
    · exact ⟨holeCost s i+n,fun x _ eq parent a =>
        (FTrack.ofDirect (a.hole ne hi (zero.frame eq pos.byte))).bind fun z => next x z eq parent⟩
    · have hd := fit.dest hs word
      exact ⟨presentCost+n,fun x _ eq parent a =>
        (a.mapped_fork hw ne dz hs hd parent (WordAt.frame word eq pos.byte)).bind fun z => next x z eq parent⟩

theorem copy_leaves_fork (hw : valid world) (tree : UserState.Tree m s) (ne : s ≠ d) (dz : d ≠ 0) :
    ∃ n, ∀ x : View, Frame (SlotInit.pages s) m x.ram → CopyInput s d x →
      memLoad x.ram 0x123feb8 64 = 0x2057c4 →
      FTrack world (s ≠ 0) D (journal d) n x (LeavesPost s d x) := by
  obtain ⟨n,scanAt⟩ := scan_stable tree d
  by_cases fit : Fits m s d
  · obtain ⟨a,ptes⟩ := small_loop_fork (D := D) hw (i := 0) tree ne dz 16384 rfl
    obtain ⟨b,pdes⟩ := large_loop_fork (D := D) hw (i := 0) tree ne dz fit 16384 rfl
    refine ⟨(((n+19)+a)+15)+b+10,fun x mem h ret => ?_⟩
    have ok : Fits x.ram s d := fit.frame mem
    have first : Cert (n+19) x (Begin s d x) :=
      (scanAt x mem h.toEntry).bind fun _ pre =>
        (setup_tables h.toEntry pre ok).bind (m := 3) fun _ tabs => tabs.beginLoop
    have smalls : FTrack world (s ≠ 0) D (journal d) (n+19+a) x (SmallLoop s d x 16384) := by
      refine (FTrack.ofDirect first).bind fun y start =>
        ptes x y mem h.parent ⟨start.toSmallRegs,start.pc,?_⟩
      rw [start.mem]
      exact Progress.start s h.target h.child
    have transition := smalls.bind (k := 15) (R := LargeLoop s d x 0)
      (fun _ endPt => FTrack.ofDirect endPt.finish)
    have full := transition.bind (k := b) (R := LargeLoop s d x 16384)
      (fun y => pdes x y mem h.parent)
    exact full.bind fun _ last => FTrack.ofDirect
      ((last.finish ret).weaken fun _ q => .inl ⟨ok,q⟩)
  · refine ⟨n+9,fun x mem h ret => ?_⟩
    have fail : ¬Fits x.ram s d := fun ok => fit (ok.frame fun q hq => (mem q hq).symm)
    apply FTrack.ofDirect
    refine (scanAt x mem h.toEntry).bind fun _ q => ?_
    exact (error_return ret (q.reject fail) q.sp q.mem).weaken
      fun _ post => .inr ⟨fail,post⟩

theorem copy_image_fork (hw : valid world) (tree : UserState.Tree m s) (ne : s ≠ d) (dz : d ≠ 0) :
    ∃ n, ∀ x : View, Caller s d x → Frame (SlotInit.pages s) m x.ram →
      mapped x.ram s = mapped m s → FTrack world (s ≠ 0) D (journal d) n x (Post s d x) := by
  cases guard : tooMany m s d with
  | true =>
    refine ⟨19+7,fun x h _ same => ?_⟩
    have bad : tooMany x.ram s d = true := by rw [tooMany,same]; exact guard
    exact FTrack.ofDirect ((count h).bind fun _ c => c.reject h bad)
  | false =>
    obtain ⟨n,call⟩ := copy_leaves_fork (D := D) hw tree ne dz
    obtain ⟨k,finish⟩ := image_return_stable m s d
    refine ⟨19+(7+(n+k)),fun x h f same => ?_⟩
    have ok : tooMany x.ram s d = false := by rw [tooMany,same]; exact guard
    refine (FTrack.ofDirect (count h)).bind (k := 7+(n+k)) fun _ c => ?_
    refine (FTrack.ofDirect (c.invoke ok)).bind (k := n+k) fun y p => ?_
    have nestedFrame : Frame (SlotInit.pages s) m y.ram := by
      rw [p.mem]
      exact f.trans (nested_pages x s)
    have ret : memLoad y.ram 0x123feb8 64 = 0x2057c4 := by
      rw [p.mem]
      exact word64_at _ _ _
    exact (call y nestedFrame (p.input h) ret).bind fun z q =>
      FTrack.ofDirect (finish x h f ok y z p q)

end Kernel.Proofs.Direct.UserImage
