import Kernel.Proofs.RoleLoaderExecInodeTruncation
import Kernel.Proofs.SlotPhysRead
import Kernel.Proofs.FamilyForkTamePlan
import Kernel.Proofs.RoleLoaderExecInodeAMap
import Kernel.Proofs.RoleLoaderExecInodeAnnot
import Kernel.Proofs.RoleLoaderExecInodeCost
import Kernel.Proofs.RoleLoaderExecInodeTameRead

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.ElfLoader Kernel.Proofs.KernelObjects.Ramfs UserMap
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure KFit (i : Fin 16) (K : Addr → Prop) : Prop where
  stack : ∀ p, K p → ¬ SlotModel.StackCopy.KStack p
  slot : ∀ p, (c6iMetalLayout.slotRange i).contains p → ¬ K p
  nmi : ∀ p, K p → ¬ NmiFrameBytes awsInterruptProfile p

def MapRoute (w : InitialWorld) (i : Fin 16) (D K : Addr → Prop) : Prop :=
  ∀ {va sp ret : Addr} {x : View}, MapCaller i va sp ret x →
    (memLoad x.ram (pte i va) 64 = 0 → ∀ j, j < 4096 →
      SlotModel.UserCopy.Bulk.slotStores true i (frameBase i va + bump j) 0) →
    SlotModel.HighCert.FTrackL w (i ≠ 0) D (SlotModel.UserCopy.Bulk.slotStores true i) K
      (mapCost x.ram i va) x (MapPost i va sp ret x)

abbrev ITrackP (w : InitialWorld) (i : Fin 16) (K D : Addr → Prop) :=
  SlotModel.HighCert.ATrackTP w (i ≠ 0) K D (SlotModel.UserCopy.Bulk.slotStores true i)

omit [Kernel.Proofs.NetworkConfig] in
theorem ITrackP.ofStack {w : InitialWorld} {i : Fin 16} {K D : Addr → Prop} {n : Nat} {x : View}
    {Q : View → Prop} (kf : KFit i K) (h : SlotModel.StackCopy.SCert n x Q) : ITrackP w i K D n x Q :=
  SlotModel.HighCert.ATrackTP.ofStack h kf.stack

end Kernel.Proofs.Direct.ProcRecovery.Load

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Read
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Layout
open Kernel.Proofs.Direct.SlotModel.UserCopy.Bulk (slotStores)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {D K : Addr → Prop} {x : View} {i : Nat} {p : Fin 16} {d : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem public_read_elf_loadP (kf : Direct.ProcRecovery.Load.KFit p K) (hw : valid w) (src : Source w x i)
    (pc : x.pc = 0x203380) (sp : x.regs[4] = 0x123fdc8)
    (arg : x.regs[7].setWidth 32 = BitVec.ofNat 32 i)
    (target : memLoad x.ram 0x123fdc8 64 = 0x20644b)
    (ptr : x.regs[2] = Direct.HighCopy.kva d)
    (start : (c6iMetalLayout.slotBase p).toNat ≤ d.toNat)
    (stop : d.toNat + x.regs[1].toNat ≤
      (c6iMetalLayout.slotBase p).toNat + c6iMetalLayout.slotSize p)
    (back : UserRun.SlotBacked x.ram p)
    (fit : x.regs[6].toNat + x.regs[1].toNat ≤ (inoSize x.ram i).toNat) :
    HighCert.ATrackTP w (p ≠ 0) K D (slotStores true p) (cost x i) x
      (fun z => Post x i 0x123fd80 0x20644b d z ∧ z.regs[0] = x.regs[1]) := by
  have st : Stack 0x123fd80 := ⟨by decide,by decide⟩
  have dst := Destination.elf_slot (i := i) st ptr start stop back
  have inSlot : ∀ l, l < length x i → (c6iMetalLayout.slotRange p).contains (d+bump l) := by
    intro l hl
    have len := length_request x i
    have high := dst.area.hi
    change (c6iMetalLayout.slotBase p).toNat ≤ (d+bump l).toNat ∧
      (d+bump l).toNat < (c6iMetalLayout.slotBase p).toNat + c6iMetalLayout.slotSize p
    unfold bump
    rw [addr_sum _ _ (by omega)]
    omega
  have log : Stores (slotStores true p) d (length x i) := by
    intro l hl _
    right
    exact ⟨rfl,inSlot l hl⟩
  refine (public_readTamePH (ret := 0x20644b) hw src st pc sp arg (by decide) target
    (fun _ => ⟨dst,log⟩) kf.stack
    (fun j hj => kf.slot _ (inSlot j hj))
    (fun ne j hj => Direct.ProcRecovery.Load.slot_public ne (inSlot j hj))
    (Nat.le_trans (c6iMetalLayout_slotBounds p).1 start)).weaken ?_
  exact fun _ h => ⟨h,h.exact_count fit⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem public_read_emptyP (kf : Direct.ProcRecovery.Load.KFit p K) (hw : valid w) (src : Source w x i)
    (pc : x.pc = 0x203380) (sp : x.regs[4] = 0x123fdc8)
    (arg : x.regs[7].setWidth 32 = BitVec.ofNat 32 i)
    (target : memLoad x.ram 0x123fdc8 64 = 0x20644b)
    (start : (c6iMetalLayout.slotBase p).toNat ≤ d.toNat) (zero : length x i = 0) :
    HighCert.ATrackTP w (p ≠ 0) K D (slotStores true p) (cost x i) x
      (fun z => Post x i 0x123fd80 0x20644b d z ∧ z.regs[0] = 0) := by
  have st : Stack 0x123fd80 := ⟨by decide,by decide⟩
  refine (public_readTamePH (ret := 0x20644b) hw src st pc sp arg (by decide) target
    (fun hl => absurd hl (by omega)) kf.stack
    (fun j hj => absurd hj (by omega)) (fun _ j hj => absurd hj (by omega))
    (Nat.le_trans (c6iMetalLayout_slotBounds p).1 start)).weaken ?_
  exact fun _ h => ⟨h,by rw [h.ax,zero]; rfl⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Read

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.ElfLoader Kernel.Proofs.KernelObjects.Ramfs UserMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

section Track
variable {i : Fin 16} {s src info done len va filesz off start d count page stop size : Addr}
  {n j nr : Nat} {zb : Bool} {x y z x0 : View} {w : InitialWorld} {D K : Addr → Prop}
  {m a b q t : Ram}
variable (kf : KFit i K) (route : MapRoute w i D K)
include kf route

omit [Kernel.Proofs.NetworkConfig] in
theorem mapRoundP (_hw : valid w) (h : Caller i s src info x)
    (a : MapAt i s 0x206340 page stop y) (p : Page page stop)
    (space : Space i y.ram) (fr : Frame UserState.Protected m y.ram) :
    ITrackP w i K D (roundCost m i page) y (Round i s page stop m y) := by
  unfold roundCost
  refine (ITrackP.ofStack kf
    (SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load.mapCall h a p space)).bind
    fun z c => ?_
  have run := (route c.call (fun _ j hj => journal_slotStores i _ _ (p.log i j hj))).tameP
  rw [p.cost (fr.trans (c.tables h)) i] at run
  refine run.bind fun u post => ?_
  refine ITrackP.ofStack kf
    ((SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load.mapTail c post).weaken ?_)
  rintro t ⟨next,mem⟩
  refine ⟨next,?_,?_⟩
  · rw [mem]; exact c.change h p fr post
  · rw [mem]; exact post.mapped

omit [Kernel.Proofs.NetworkConfig] in
theorem mapLoopP (hw : valid w) (h : Caller i s src info x)
    (a : MapAt i s 0x206340 page stop y) (p : Page page stop)
    (space : Space i y.ram) (fr : Frame UserState.Protected m y.ram)
    (k : Nat) (eq : pagesLeft page stop = k) :
    ITrackP w i K D (charge i k page m) y (MapExit i s page stop (grow i k page m) y) := by
  induction k generalizing page m y with
  | zero => have := p.left; omega
  | succ k ih =>
    rw [charge,grow]
    refine (mapRoundP kf route hw h a p space fr).bind fun z r => ?_
    have next : pagesLeft (page+4096) stop = k := by have := p.left; omega
    by_cases more : (page+4096).toNat < stop.toNat
    · have cursor := r.next
      rw [mapNext,ite_eq_left more] at cursor
      exact (ih cursor (p.next more) r.change.space r.change.tables next).weaken
        fun _ rest => r.follow p rest
    · have done : k = 0 := by unfold pagesLeft at next; omega
      rw [done,charge,grow]
      exact .done (r.last p more)

omit [Kernel.Proofs.NetworkConfig] in
theorem mapSegmentP (hw : valid w) (h : Caller i s src info x)
    (a : MapAt i s 0x206340 (firstPage t j) (Check.endVal t (phAt j)) y)
    (v : PhdrValid t (phAt j) size) (space : Space i y.ram)
    (fr : Frame UserState.Protected m y.ram) :
    let page := firstPage t j
    let stop := Check.endVal t (phAt j)
    let k := pagesLeft page stop
    ITrackP w i K D (charge i k page m) y (MapExit i s page stop (grow i k page m) y) :=
  mapLoopP kf route hw h a (firstValid v) space fr _ rfl

omit [Kernel.Proofs.NetworkConfig] in
omit route in
theorem fillP (hw : valid w) (h : Caller i 0x123fe40 src info x)
    (a : Clipped i 0x123fe40 done len va filesz y z) (zero : filesz.toNat ≤ done.toNat)
    (dst : Destination i (physical i (done+va)) (copyCount va len filesz done).toNat)
    (back : UserRun.SlotBacked y.ram i) :
    let n := copyCount va len filesz done
    ITrackP w i K D (fillCost n) z
      (fun r => Progress i 0x123fe40 (done+n) y r ∧ Bytes r.ram (physical i (done+va)).toNat n.toNat
        (fun _ => 0)) := by
  dsimp only [fillCost]
  refine (ITrackP.ofStack kf
    (SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load.fillCall h a zero
      (a.fillBytes zero) dst back)).bind fun t c => ?_
  have inSlot : ∀ k, k < (copyCount va len filesz done).toNat →
      (c6iMetalLayout.slotRange i).contains (physical i (done+va) + bump k) :=
    fun k hk => (journal_slotStores i _ 0 (dst.log k hk 0)).2
  refine (SlotModel.StackCopy.HighCopy.memset_tameP c.call
    (fun ne k hk => slot_public ne (inSlot k hk)) (fun k hk => kf.slot _ (inSlot k hk))
    kf.stack (SlotModel.ProcRecovery.Load.Destination.offKey dst hw)
    (fun k hk => journal_slotStores i _ _ (dst.log k hk _)) (by decide) (by decide)).bind
    fun u post => ?_
  refine ITrackP.ofStack kf
    ((SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load.fillReturn c post).weaken ?_)
  rintro r ⟨head,mem⟩
  refine ⟨⟨head,?_⟩,?_⟩
  · rw [mem]
    exact transfer h dst a.frame c.mem post.frame post.keep back
  · rw [mem]
    have zeroByte : Fill.value t = 0 := by rw [Fill.value,c.zero]; rfl
    simpa only [zeroByte] using post.filled

omit [Kernel.Proofs.NetworkConfig] in
omit route in
theorem copyInodeP (hw : valid w) (h : Caller i 0x123fe40 src info x)
    (a : Fragment i 0x123fe40 done d start count 0x20643c y z)
    (source : memLoad y.ram (0x123fe40-56) 64 = src)
    (ino : memLoad y.ram (src+4) 32 = BitVec.ofNat 32 n)
    (rs : SlotModel.FsRun.Read.Source w y n)
    (dst : Destination i d count.toNat) (back : UserRun.SlotBacked y.ram i)
    (fit : start.toNat + count.toNat ≤ (inoSize y.ram n).toNat) :
    ITrackP w i K D
      (inodeCost z n 0x123fe40 count) z
      (fun v => IProgress i 0x123fe40 (done+count) y v) := by
  unfold inodeCost
  refine (ITrackP.ofStack kf
    (SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load.inodeCall h a source ino)).bind fun t c => ?_
  have nb := rs.bound
  have ft : Frame (offLookup 0x123fe40) y.ram t.ram := by
    rw [c.mem]
    exact a.frame.trans (h.scratchFrame _ _)
  have srcT : SlotModel.FsRun.Read.Source w t n := by
    apply rs.frame
    apply ft.mono
    intro p hp
    unfold offLookup Window
    simp only [BitVec.reduceToNat]
    rcases hp with ⟨lo,hi⟩ | pool
    · omega
    · have := Nat.le_trans
        (show 2^32 ≤ Kernel.Spec.Layout.c6iMetalLayout.ramfsPool.base.toNat by decide) pool.1
      omega
  have sizeT : inoSize t.ram n = inoSize y.ram n := by
    have ia := inodeAddr_toNat nb
    have e : (inodeAddr n + 8).toNat = 0x222ae0 + 8296*n + 8 := by
      rw [show (8 : Addr) = BitVec.ofNat 64 8 from rfl,addr_sum _ _ (by rw [ia]; omega),ia]
    unfold inoSize
    apply ft.load
    refine ⟨by rw [e]; omega,by rw [e]; omega,?_⟩
    intro p lo hi
    unfold offLookup Window
    simp only [BitVec.reduceToNat]
    omega
  have backT : UserRun.SlotBacked t.ram i := h.scratchBack ft back
  have costEq : SlotModel.FsRun.Read.cost t n =
      SlotModel.FsRun.Read.cost (readView z 0x123fe40 count) n := by
    apply SlotModel.FsRun.Read.cost_congr
    · rw [c.offset]
      simp [readView,View.put,a.offset]
    · rw [c.len]
      simp [readView,View.put]
    · rw [c.mem]
      rfl
    · intro j
      rw [c.mem]
      rfl
  rw [← costEq]
  have slotBig : 0x2000000 ≤ c6iMetalLayout.slotSize i := by
    simp only [Kernel.Spec.Layout.c6iMetalLayout]
    split <;> omega
  have call := SlotModel.FsRun.Read.public_read_elf_loadP (D := D) kf (p := i) (d := d) hw srcT c.pc
    (c.sp.trans (by decide)) c.arg
    (by
      rw [c.mem]
      unfold pushed
      rw [show (0x123fe40 : Addr) - 120 = 0x123fdc8 by decide]
      exact read_back _ _ _ (by decide) (by decide))
    c.ptr dst.lo (by rw [c.len]; have := dst.hi; omega) backT
    (by rw [c.offset,c.len,sizeT]; exact fit)
  refine call.bind ?_
  rintro u ⟨post,ax⟩
  have post' : SlotModel.FsRun.Read.Post t n (0x123fe40-192) 0x20644b d u := by
    rw [show (0x123fe40 : Addr) - 192 = 0x123fd80 by decide]
    exact post
  refine ITrackP.ofStack kf
    ((SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load.inodeReturn c post' ax).weaken ?_)
  rintro v ⟨head,mem⟩
  have len : SlotModel.FsRun.Read.length t n ≤ count.toNat := by
    unfold SlotModel.FsRun.Read.length
    rw [c.len]
    exact Nat.min_le_right _ _
  have dlo := dst.lo
  have dhi := dst.hi
  refine ⟨head,⟨?_,?_⟩⟩
  · rw [mem]
    intro p ⟨stack,cell⟩
    have p1 : offLookup 0x123fe40 p := by
      unfold offLookup Window at *
      simp only [BitVec.reduceToNat] at *
      omega
    refine (post.frame p ⟨?_,?_⟩).trans (ft p p1)
    · unfold Window at *
      simp only [BitVec.reduceToNat] at *
      omega
    · unfold data Window at cell
      unfold Window
      omega
  · rw [mem]
    exact fun p hp => post.keep p (backT p hp)

omit [Kernel.Proofs.NetworkConfig] in
omit route in
theorem copyInodeYP (hw : valid w) (h : Caller i 0x123fe40 src info x)
    (a : Fragment i 0x123fe40 done d start count 0x20643c y z)
    (source : memLoad y.ram (0x123fe40-56) 64 = src)
    (ino : memLoad y.ram (src+4) 32 = BitVec.ofNat 32 n)
    (rs : SlotModel.FsRun.Read.Source w y n)
    (dst : Destination i d count.toNat) (back : UserRun.SlotBacked y.ram i)
    (fit : start.toNat + count.toNat ≤ (inoSize y.ram n).toNat) :
    ITrackP w i K D (inodeRoundReadCost y n start count) z (fun v => IProgress i 0x123fe40 (done+count) y v) := by
  rw [← inodeCost_eq h a rs]
  exact copyInodeP kf hw h a source ino rs dst back fit

omit [Kernel.Proofs.NetworkConfig] in
omit route in
theorem shortInodeP (hw : valid w) (h : Caller i 0x123fe40 src info x)
    (a : Fragment i 0x123fe40 done d start count 0x20643c y z)
    (source : memLoad y.ram (0x123fe40-56) 64 = src)
    (ino : memLoad y.ram (src+4) 32 = BitVec.ofNat 32 n)
    (rs : SlotModel.FsRun.Read.Source w y n)
    (dst : Destination i d count.toNat) (back : UserRun.SlotBacked y.ram i)
    (zero : inoSize y.ram n = 0) (more : count ≠ 0)
    (words : Direct.UserCopy.Words (0x123fe40-40) 0x2016fd x y.ram) :
    ITrackP w i K D (truncatedRoundReadCost y n start count) z
      (fun v => ∃ u : View, ITransfer i 0x123fe40 y.ram u.ram ∧ ShortExit 0x123fe40 x u v) := by
  have eq := inodeCost_eq h a rs
  unfold inodeCost inodeRoundReadCost at eq
  have ceq : SlotModel.FsRun.Read.cost (readView z 0x123fe40 count) n =
      SlotModel.FsRun.Read.cost (refView y start count) n := by omega
  unfold truncatedRoundReadCost
  rw [← ceq]
  refine (ITrackP.ofStack kf
    (SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load.inodeCall h a source ino)).bind
    fun t c => ?_
  have nb := rs.bound
  have ft : Frame (offLookup 0x123fe40) y.ram t.ram := by
    rw [c.mem]
    exact a.frame.trans (h.scratchFrame _ _)
  have srcT : SlotModel.FsRun.Read.Source w t n := by
    apply rs.frame
    apply ft.mono
    intro p hp
    unfold offLookup Window
    simp only [BitVec.reduceToNat]
    rcases hp with ⟨lo,hi⟩ | pool
    · omega
    · have := Nat.le_trans
        (show 2^32 ≤ Kernel.Spec.Layout.c6iMetalLayout.ramfsPool.base.toNat by decide) pool.1
      omega
  have sizeT : inoSize t.ram n = inoSize y.ram n := by
    have ia := inodeAddr_toNat nb
    have e : (inodeAddr n + 8).toNat = 0x222ae0 + 8296*n + 8 := by
      rw [show (8 : Addr) = BitVec.ofNat 64 8 from rfl,addr_sum _ _ (by rw [ia]; omega),ia]
    unfold inoSize
    apply ft.load
    refine ⟨by rw [e]; omega,by rw [e]; omega,?_⟩
    intro p lo hi
    unfold offLookup Window
    simp only [BitVec.reduceToNat]
    omega
  have backT : UserRun.SlotBacked t.ram i := h.scratchBack ft back
  have costEq : SlotModel.FsRun.Read.cost t n =
      SlotModel.FsRun.Read.cost (readView z 0x123fe40 count) n := by
    apply SlotModel.FsRun.Read.cost_congr
    · rw [c.offset]
      simp [readView,View.put,a.offset]
    · rw [c.len]
      simp [readView,View.put]
    · rw [c.mem]
      rfl
    · intro j
      rw [c.mem]
      rfl
  rw [← costEq]
  have len0 : SlotModel.FsRun.Read.length t n = 0 := by
    unfold SlotModel.FsRun.Read.length
    rw [sizeT,zero]
    simp
  have call := SlotModel.FsRun.Read.public_read_emptyP (D := D) kf (p := i) (d := d) hw srcT c.pc
    (c.sp.trans (by decide)) c.arg
    (by
      rw [c.mem]
      unfold pushed
      rw [show (0x123fe40 : Addr) - 120 = 0x123fdc8 by decide]
      exact read_back _ _ _ (by decide) (by decide))
    dst.lo len0
  refine call.bind ?_
  rintro u ⟨post,ax⟩
  have dlo := dst.lo
  have dhi := dst.hi
  have slotLo : 47 * 2^30 ≤ (c6iMetalLayout.slotBase i).toNat := (c6iMetalLayout_slotBounds i).1
  have tr : ITransfer i 0x123fe40 y.ram u.ram := by
    refine ⟨?_,fun p hp => post.keep p (backT p hp)⟩
    intro p ⟨stack,cell⟩
    have p1 : offLookup 0x123fe40 p := by
      unfold offLookup Window at *
      simp only [BitVec.reduceToNat] at *
      omega
    refine (post.frame p ⟨?_,?_⟩).trans (ft p p1)
    · unfold Window at *
      simp only [BitVec.reduceToNat] at *
      omega
    · unfold data Window at cell
      unfold Window
      omega
  have sp : u.regs[4] = 0x123fe40-112 := by rw [post.sp]; decide
  have bp : u.regs[5] = 0x123fe40 := (post.regs 5 (by decide) (by decide)).trans c.bp
  have bx : u.regs[3] ≠ 0 := by
    rw [(post.regs 3 (by decide) (by decide)).trans c.bytes]
    exact more
  have w' : Direct.UserCopy.Words (0x123fe40-40) 0x2016fd x u.ram := by
    refine words.frame h.saved (tr.frame.mono ?_)
    intro p hp
    have e : ((0x123fe40 : Addr)-40).toNat = 0x123fe18 := by decide
    rw [e] at hp
    unfold offInode data Window
    unfold Window at hp
    simp only [BitVec.reduceToNat]
    omega
  refine ITrackP.ofStack kf ((SlotModel.StackCopy.ProcRecovery.Load.shortExit h post.pc sp bp ax bx w').weaken ?_)
  exact fun v e => ⟨u,tr,e⟩

omit [Kernel.Proofs.NetworkConfig] in
omit route in
theorem readFileP (hw : valid w) (h : Caller i 0x123fe40 src info x)
    (a : Clipped i 0x123fe40 done len va filesz y z)
    (p : IPreparedG w i 0x123fe40 src n j m y.ram x0)
    (pos : memLoad y.ram (0x123fe40-88) 64 = off) (early : done.toNat < filesz.toNat)
    (c : CopyStep va len off filesz (elfSrcSize y.ram src) done (copyCount va len filesz done))
    (hasFile : 0 < (phFilesz m (phAt j)).toNat) :
    ITrackP w i K D
      (10 + (11 + (2 + inodeRoundReadCost x0 n (done+off) (copyCount va len filesz done)))) z
      (fun v => IProgress i 0x123fe40 (done + copyCount va len filesz done) y v) := by
  have fit := fileSize c early
  refine (ITrackP.ofStack kf
    (SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load.selectFile a early c)).bind fun _ b => ?_
  refine (ITrackP.ofStack kf
    (SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load.rangeCheck h b pos p.source fit)).bind fun _ f => ?_
  refine (ITrackP.ofStack kf
    (SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load.inodeBranch f p.kind)).bind fun _ g => ?_
  rw [p.size hasFile] at fit
  rw [← inodeRoundReadCost_reference p]
  exact copyInodeYP kf hw h g p.source p.ino (p.rs y rfl) (target i c) p.space.backed fit

omit [Kernel.Proofs.NetworkConfig] in
omit route in
theorem copyRoundP (hw : valid w) (h : Caller i 0x123fe40 src info x)
    (a : CopyHead i 0x123fe40 done y) (p : IPreparedG w i 0x123fe40 src n j m y.ram x0)
    (more : done.toNat < (phMemsz m (phAt j)).toNat) :
    ITrackP w i K D
      (fragmentCostI x0 n (phVa m (phAt j)) (phMemsz m (phAt j)) (phFilesz m (phAt j))
        (phOff m (phAt j)) done) y
      (fun v => IProgress i 0x123fe40
        (done + copyCount (phVa m (phAt j)) (phMemsz m (phAt j)) (phFilesz m (phAt j)) done) y v) := by
  obtain ⟨small,mapped⟩ := p.mapped done more
  have c := copy_step p.valid more
  dsimp only [fragmentCostI]
  refine (ITrackP.ofStack kf
    (SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load.lookup h a more p.fields.len p.fields.va p.space small mapped)).bind
    fun _ b => ?_
  refine (ITrackP.ofStack kf
    (SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load.clip h b small p.fields.file)).bind fun _ f => ?_
  split
  · rename_i zero
    exact (fillP kf hw h f zero (target i c) p.space.backed).weaken fun _ res => res.1.toI (by decide)
  · rename_i early
    exact readFileP kf hw h f p p.fields.off (Nat.lt_of_not_ge early) c
      (by have := Nat.lt_of_not_ge early; omega)

omit [Kernel.Proofs.NetworkConfig] in
omit route in
theorem copyLoopP (hw : valid w) (h : Caller i 0x123fe40 src info x)
    (a : CopyHead i 0x123fe40 done y) (p : IPreparedG w i 0x123fe40 src n j m y.ram x0)
    (bound : done.toNat ≤ (phMemsz m (phAt j)).toNat) (k : Nat)
    (rem : (phMemsz m (phAt j)).toNat-done.toNat ≤ k) :
    ITrackP w i K D
      (copyChargeI x0 n (phVa m (phAt j)) (phMemsz m (phAt j)) (phFilesz m (phAt j))
        (phOff m (phAt j)) k done)
      y (ICopyExit i 0x123fe40 (phMemsz m (phAt j)) y) := by
  induction k generalizing done y with
  | zero =>
    rw [copyChargeI]
    exact (ITrackP.ofStack kf (SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load.copyDone h a
      (BitVec.eq_of_toNat_eq (by omega)) p.fields.len p.space.backed)).weaken
      fun _ e => e.toI (by decide)
  | succ k ih =>
    rw [copyChargeI]
    split
    · rename_i more
      refine (copyRoundP kf hw h a p more).bind fun z res => ?_
      have c := copy_step p.valid more
      have left := Nat.lt_of_lt_of_le c.decreases rem
      exact (ih res.toCopyHead (p.after h res.change) c.fits (Nat.le_of_lt_succ left)).weaken
        fun _ result => res.follow result
    · exact (ITrackP.ofStack kf (SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load.copyDone h a
        (BitVec.eq_of_toNat_eq (by omega)) p.fields.len p.space.backed)).weaken
        fun _ e => e.toI (by decide)

omit [Kernel.Proofs.NetworkConfig] in
omit route in
theorem copySegmentP (hw : valid w) (h : Caller i 0x123fe40 src info x)
    (a : CopyHead i 0x123fe40 0 y) (p : IPreparedG w i 0x123fe40 src n j m y.ram x0) :
    ITrackP w i K D
      (segmentCopyCostI x0 n m j) y (ICopyExit i 0x123fe40 (phMemsz m (phAt j)) y) :=
  copyLoopP kf hw h a p (Nat.zero_le _) _ (Nat.sub_le _ _)

omit [Kernel.Proofs.NetworkConfig] in
omit route in
theorem shortRoundP (hw : valid w) (h : Caller i 0x123fe40 src info x)
    (a : CopyHead i 0x123fe40 0 y) (p : IPreparedS w i 0x123fe40 src n j m y.ram x0)
    (pos : 0 < (phFilesz m (phAt j)).toNat)
    (words : Direct.UserCopy.Words (0x123fe40-40) 0x2016fd x y.ram) :
    ITrackP w i K D (shortRoundCost x0 n (phVa m (phAt j)) (phMemsz m (phAt j)) (phFilesz m (phAt j))
        (phOff m (phAt j))) y
      (fun v => ∃ u : View, ITransfer i 0x123fe40 y.ram u.ram ∧ ShortExit 0x123fe40 x u v) := by
  have more : (0 : Addr).toNat < (phMemsz m (phAt j)).toNat := by
    simpa using p.valid.2.1
  obtain ⟨small,mapped⟩ := p.mapped 0 more
  have c := copy_step p.valid more
  have early : (0 : Addr).toNat < (phFilesz m (phAt j)).toNat := by simpa using pos
  have fit := fileSize c early
  dsimp only [shortRoundCost]
  refine (ITrackP.ofStack kf
    (SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load.lookup h a more
      p.fields.len p.fields.va p.space small mapped)).bind fun _ b => ?_
  refine (ITrackP.ofStack kf
    (SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load.clip h b small
      p.fields.file)).bind fun _ f => ?_
  refine (ITrackP.ofStack kf
    (SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load.selectFile f early c)).bind
    fun _ b => ?_
  refine (ITrackP.ofStack kf
    (SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load.rangeCheck h b
      p.fields.off p.source fit)).bind fun _ f => ?_
  refine (ITrackP.ofStack kf
    (SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load.inodeBranch f p.kind)).bind
    fun _ g => ?_
  have nz : copyCount (phVa m (phAt j)) (phMemsz m (phAt j)) (phFilesz m (phAt j)) 0 ≠ 0 := by
    intro e
    have := c.positive
    rw [e] at this
    simp at this
  rw [← truncatedRoundReadCost_reference p]
  exact shortInodeP kf hw h g p.source p.ino (p.rs y rfl) (target i c) p.space.backed p.zero nz words

omit [Kernel.Proofs.NetworkConfig] in
omit route in
theorem endCopyP (h : Caller i s src info x) (p : IRowInputG w i s src info n zb a m x0)
    (delta : Delta i s m b y.ram) (ready : IPreparedG w i s src n j m y.ram x0)
    (post : ICopyExit i s (phMemsz m (phAt j)) y z) :
    ITrackP w i K D 12 z
      (fun u => Bottom i s info j u ∧ Delta i s m b u.ram) := by
  have through := delta.trans (post.change.delta h ready.space delta.tables)
  have ptr := (p.after h through).dest
  have idx := (ready.after h post.change).fields.index
  refine ITrackP.ofStack kf
    ((SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load.status h post.toBase post.pc ptr idx).weaken ?_)
  rintro t ⟨next,fr⟩
  exact ⟨next,through.trans (localDelta h through.space through.tables
    (fr.mono fun _ no hit => no (.inr hit)))⟩

omit [Kernel.Proofs.NetworkConfig] in
omit route in
theorem afterMapP (hw : valid w) (h : Caller i 0x123fe40 src info x)
    (p : IRowInputG w i 0x123fe40 src info n zb a m x0) (v : PhdrValid m (phAt j) (elfSrcSize m src))
    (post : MapExit i 0x123fe40 (firstPage m j) (Check.endVal m (phAt j)) b y z)
    (prior : Delta i 0x123fe40 m a y.ram) (f : Fields 0x123fe40 j m y.ram)
    (ns : 0 < (phFilesz m (phAt j)).toNat → zb = false) :
    ITrackP w i K D
      (afterMapCostI x0 n m j) z
      (fun u => Bottom i 0x123fe40 info j u ∧ Delta i 0x123fe40 m b u.ram) := by
  unfold afterMapCostI
  refine (ITrackP.ofStack kf
    (SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load.copyStart h post.toBase post.pc)).bind ?_
  rintro t ⟨head,mem⟩
  have state := post.prepareG h p v prior f ns
  rw [← mem] at state
  refine (copySegmentP kf hw h head state.2).bind fun _ done => ?_
  exact endCopyP kf h p state.1 state.2 done

omit [Kernel.Proofs.NetworkConfig] in
theorem loadSegmentP (hw : valid w) (h : Caller i 0x123fe40 src info x)
    (p : IRowInputG w i 0x123fe40 src info n zb a y.ram x0) (sel : Selected i 0x123fe40 info j y z)
    (hi : j < 16) (load : phType y.ram (phAt j) = 1)
    (v : PhdrValid y.ram (phAt j) (elfSrcSize y.ram src))
    (ns : 0 < (phFilesz y.ram (phAt j)).toNat → zb = false) :
    ITrackP w i K D
      (segmentCostI i x0 n y.ram j a) z
      (fun u => Bottom i 0x123fe40 info j u ∧
        Delta i 0x123fe40 y.ram (grow i (pageCount y.ram j) (firstPage y.ram j) a) u.ram) := by
  unfold segmentCostI pageCount
  refine (ITrackP.ofStack kf
    (SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load.segment h sel hi load v)).bind ?_
  rintro t ⟨map,f,fr⟩
  have spill := p.spill h fr
  refine (mapSegmentP kf route hw h map v spill.space spill.tables).bind fun _ post => ?_
  exact afterMapP kf hw h p v post spill f ns

omit [Kernel.Proofs.NetworkConfig] in
theorem selectedRowP (hw : valid w) (h : Caller i 0x123fe40 src info x)
    (p : IRowInputG w i 0x123fe40 src info n zb a y.ram x0) (sel : Selected i 0x123fe40 info j y z)
    (rows : ValidatedPhdrs y.ram nr (elfSrcSize y.ram src)) (hi : j < nr)
    (ns : phType y.ram (phAt j) = 1 → 0 < (phFilesz y.ram (phAt j)).toNat → zb = false) :
    ITrackP w i K D
      (if phType y.ram (phAt j) = 1 then segmentCostI i x0 n y.ram j a else 0) z
      (fun u => Bottom i 0x123fe40 info j u ∧ Delta i 0x123fe40 y.ram (nextTable i y.ram j a) u.ram) := by
  unfold nextTable
  by_cases load : phType y.ram (phAt j) = 1
  · rw [ite_eq_left load,ite_eq_left load]
    exact loadSegmentP kf route hw h p sel (Nat.lt_of_lt_of_le hi rows.2.1) load ((rows.2.2 j hi).2.2 load)
      (ns load)
  · rw [ite_eq_right load,ite_eq_right load]
    refine .done ⟨sel.skip load,?_⟩
    rw [sel.mem]
    exact ⟨p.space,Frame.refl _,p.tables,id,fun _ _ => id⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem oneP (hw : valid w) (h : Caller i 0x123fe40 src info x)
    (p : IRowInputG w i 0x123fe40 src info n zb a y.ram x0) (head : Head i 0x123fe40 info j y)
    (rows : ValidatedPhdrs y.ram nr (elfSrcSize y.ram src)) (hi : j < nr)
    (count : memLoad y.ram (info+16) 32 = BitVec.ofNat 32 nr)
    (ns : phType y.ram (phAt j) = 1 → 0 < (phFilesz y.ram (phAt j)).toNat → zb = false) :
    ITrackP w i K D
      (oneCostI i x0 n y.ram j a) y
      (fun u => successor i 0x123fe40 info j nr u ∧
        Delta i 0x123fe40 y.ram (nextTable i y.ram j a) u.ram) := by
  unfold oneCostI
  refine (ITrackP.ofStack kf
    (SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load.classify head (Nat.lt_of_lt_of_le hi rows.2.1))).bind
    fun _ sel => ?_
  refine (selectedRowP kf route hw h p sel rows hi ns).bind ?_
  rintro z ⟨bottom,change⟩
  have get := h.readCount change.outside count
  refine ITrackP.ofStack kf
    ((SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load.advance h bottom get hi rows.2.1).weaken ?_)
  rintro u ⟨next,mem⟩
  exact ⟨next,mem.symm ▸ change⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem shortSegmentP (hw : valid w) (h : Caller i 0x123fe40 src info x)
    (p : IRowInputG w i 0x123fe40 src info n zb a y.ram x)
    (pre : Delta i 0x123fe40 (started 0x123fe40 src info x) a y.ram)
    (sel : Selected i 0x123fe40 info j y z) (hi : j < 16) (load : phType y.ram (phAt j) = 1)
    (v : PhdrValid y.ram (phAt j) (elfSrcSize y.ram src))
    (pos : 0 < (phFilesz y.ram (phAt j)).toNat) (sz : zb = true) :
    ITrackP w i K D (shortSegCost i x n y.ram j a) z (ShortPost i 0x123fe40 info x) := by
  unfold shortSegCost pageCount
  refine (ITrackP.ofStack kf
    (SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load.segment h sel hi load v)).bind ?_
  rintro t ⟨map,f,fr⟩
  have spill := p.spill h fr
  refine (mapSegmentP kf route hw h map v spill.space spill.tables).bind fun _ post => ?_
  refine (ITrackP.ofStack kf
    (SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load.copyStart h post.toBase
      post.pc)).bind ?_
  rintro t ⟨head,mem⟩
  have state := post.prepareS h p v spill f sz
  rw [← mem] at state
  have d1 := pre.trans state.1
  have words : Direct.UserCopy.Words (0x123fe40-40) 0x2016fd x t.ram := h.returns d1.frame
  refine (shortRoundP kf hw h head state.2 pos words).weaken ?_
  rintro r ⟨u,tr,e⟩
  have d2 := d1.trans (tr.delta h d1.space d1.tables)
  have d3 := d2.trans (localDelta h d2.space d2.tables
    ((shortFrame h u.ram).mono fun _ no hit => no (.inr hit)))
  exact e.post h d3

omit [Kernel.Proofs.NetworkConfig] in
theorem oneShortP (hw : valid w) (h : Caller i 0x123fe40 src info x)
    (p : IRowInputG w i 0x123fe40 src info n zb a y.ram x)
    (pre : Delta i 0x123fe40 (started 0x123fe40 src info x) a y.ram)
    (head : Head i 0x123fe40 info j y)
    (rows : ValidatedPhdrs y.ram nr (elfSrcSize y.ram src)) (hi : j < nr)
    (load : phType y.ram (phAt j) = 1) (pos : 0 < (phFilesz y.ram (phAt j)).toNat) (sz : zb = true) :
    ITrackP w i K D (oneShortCost i x n y.ram j a) y (ShortPost i 0x123fe40 info x) := by
  unfold oneShortCost
  refine (ITrackP.ofStack kf
    (SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load.classify head
      (Nat.lt_of_lt_of_le hi rows.2.1))).bind fun _ sel => ?_
  exact shortSegmentP kf route hw h p pre sel (Nat.lt_of_lt_of_le hi rows.2.1) load
    ((rows.2.2 j hi).2.2 load) pos sz

omit [Kernel.Proofs.NetworkConfig] in
theorem iterateRowsP (hw : valid w) (h : Caller i 0x123fe40 src info x)
    (p : IRowInputG w i 0x123fe40 src info n zb a y.ram x)
    (pre : Delta i 0x123fe40 (started 0x123fe40 src info x) a y.ram)
    (head : Head i 0x123fe40 info j y)
    (rows : ValidatedPhdrs x.ram nr (elfSrcSize x.ram src))
    (count : memLoad x.ram (info+16) 32 = BitVec.ofNat 32 nr)
    (fr : Frame (outside i 0x123fe40) x.ram y.ram) (hi : j < nr)
    (k : Nat) (eq : j+k = nr) :
    ITrackP w i K D (rowsCostG i x n zb x.ram k j a) y
      (cond (hasShort zb x.ram k j) (ShortPost i 0x123fe40 info x)
        (RowsExit i 0x123fe40 y.ram (finalTable i x.ram k j a))) := by
  induction k generalizing j a y with
  | zero => omega
  | succ k ih =>
    have lt := Nat.lt_of_lt_of_le hi rows.2.1
    obtain ⟨ty,_,_,file,_⟩ := row_frame (h.scratch fr) j lt
    rw [rowsCostG]
    by_cases hs : rowShort zb x.ram j = true
    · rw [ite_eq_left hs]
      have hp : hasShort zb x.ram (k+1) j = true := by simp [hasShort,hs]
      rw [hp]
      simp only [rowShort,Bool.and_eq_true,decide_eq_true_eq] at hs
      obtain ⟨⟨sz,load⟩,pos⟩ := hs
      have run := oneShortP kf route (D := D) hw h p pre head (h.rows fr rows) hi (ty.trans load)
        (by rw [file]; exact pos) sz
      rw [oneShort_frame (h.scratch fr) lt] at run
      exact run
    · rw [ite_eq_right hs]
      have hp : hasShort zb x.ram (k+1) j = hasShort zb x.ram k (j+1) := by simp [hasShort,hs]
      rw [hp,finalTable]
      have ns : phType y.ram (phAt j) = 1 → 0 < (phFilesz y.ram (phAt j)).toNat → zb = false := by
        intro l pz
        cases hz : zb
        · rfl
        · exfalso
          apply hs
          rw [ty] at l
          rw [file] at pz
          simp [rowShort,hz,l,pz]
      have line := one_frame (h.scratch fr) lt i a
      have lineI := one_frameI (x0 := x) (n := n) (h.scratch fr) lt i a
      have run := oneP kf route (D := D) hw h p head (h.rows fr rows) hi (h.readCount fr count) ns
      rw [lineI,line.2] at run
      refine run.bind ?_
      rintro z ⟨next,delta⟩
      unfold successor at next
      split at next
      · rename_i more
        have rest := ih (p.after h delta) (pre.trans delta) next (fr.trans delta.outside) more (by omega)
        refine rest.weaken ?_
        intro u post
        cases hk : hasShort zb x.ram k (j+1)
        · rw [hk] at post
          exact ⟨post.pc,post.sp,delta.trans post.delta⟩
        · rw [hk] at post
          exact post
      · have last : k = 0 := by omega
        subst last
        simp only [hasShort,rowsCostG,finalTable,Bool.cond_false]
        exact .done ⟨next.1,next.2,delta⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem inodeTrackP (hw : valid w) (h : Caller i 0x123fe40 src info x)
    (rs : ∀ y : View, y.ram = x.ram → SlotModel.FsRun.Read.Source w y n)
    (ino : memLoad x.ram (src+4) 32 = BitVec.ofNat 32 n) (kind : elfSrcKind x.ram src ≠ 0)
    (size : elfSrcSize x.ram src = inoSize x.ram n ∨ inoSize x.ram n = 0) :
    ITrackP w i K D (inodeLoadCostG i x n (decide (elfSrcSize x.ram src ≠ inoSize x.ram n)) info) x
      (fun z => BootPost i 0x123fe40 info x z ∨ ShortPost i 0x123fe40 info x z) := by
  unfold inodeLoadCostG
  refine (ITrackP.ofStack kf
    (SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load.enter h)).bind ?_
  rintro y ⟨head,mem⟩
  have pre := h.rowInputG rs ino kind size
  have frame := h.startFrame
  have start : Delta i 0x123fe40 (started 0x123fe40 src info x) x.ram (started 0x123fe40 src info x) :=
    ⟨pre.space,Frame.refl _,pre.tables,id,fun _ _ => id⟩
  have start' : Delta i 0x123fe40 (started 0x123fe40 src info x) x.ram y.ram := by
    rw [mem]
    exact start
  rw [← mem] at pre frame
  obtain ⟨rows,count⟩ := h.headerRows
  have run := iterateRowsP kf route (D := D) hw h pre start' head rows count frame rows.1 _ (Nat.zero_add _)
  cases hb : hasShort (decide (elfSrcSize x.ram src ≠ inoSize x.ram n)) x.ram (headerCount x.ram info) 0
  · rw [hb] at run
    refine run.bind fun z done => ?_
    rw [mem] at done
    exact (ITrackP.ofStack kf
      (SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Load.finish h done)).weaken
      fun _ b => .inl b
  · rw [hb] at run
    exact run.bind (k := 0) fun _ post => .done (.inr post)

end Track

end Kernel.Proofs.Direct.ProcRecovery.Load

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (ReadsAt ParkKeep StoresAvoid park_before costCarry)
open SlotModel.NanoTime.Sys (WithControl)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k n t : Nat} {a d : PlatformState} {o : StepObs} {i : Fin 16} {K : Addr → Prop} {R : Resume.Post}

abbrev SlotTameK (i : Fin 16) (K : Addr → Prop) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) : Check :=
  WithControl (SlotModel.HighCert.KernelCode.Checked (fun _ => False)
    (SlotModel.UserCopy.Bulk.slotStores true i) w e sig (SlotModel.HighCert.TameCheck (i ≠ 0) K w e sig))

end Kernel.Proofs.Direct.Assembly.Slice

namespace Kernel.Proofs.Direct.SlotModel.Selected
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k n : Nat} {i : Fin 16} {src info : Addr} {K : Addr → Prop}

theorem inodeLoadTameP (kf : ProcRecovery.Load.KFit i K)
    (route : ProcRecovery.Load.MapRoute w i (fun _ => False) K)
    (sel : Selected w e i b) (he : EnvValid c6iMetalLayout e)
    (dma : FlowCert.DmaBacked b.cpu.external)
    (h : ProcRecovery.Load.Caller i 0x123fe40 src info (view b))
    (rs : ∀ y : View, y.ram = b.cpu.external → SlotModel.FsRun.Read.Source w y n)
    (ino : memLoad b.cpu.external (src+4) 32 = BitVec.ofNat 32 n)
    (kind : elfSrcKind b.cpu.external src ≠ 0)
    (size : elfSrcSize b.cpu.external src = KernelObjects.Ramfs.inoSize b.cpu.external n ∨
      KernelObjects.Ramfs.inoSize b.cpu.external n = 0) :
    Resume.PlanCost e sig (Assembly.Slice.SlotTameK i K w e sig)
      (inodeLoadCostAfterValidation i (view b) n src info) k b
      (fun _ c => HighCert.KernelResult (fun _ => False) w e b (InodeLoadPost i info (view b)) c) := by
  have start := HighCert.Ready.ofImage sel.ready sel.image dma
  have proof := ProcRecovery.Load.inodeTrackP kf route sel.ready.world h rs ino kind size
  refine (HighCert.ATrackTP.follow (i := k) (sig := sig) proof
    (UserCopy.Bulk.slotStores.protects sel.ready.world true i) (kernelHandler he) start sel.kernel
    (.refl _) (.refl _) (HighCert.policyBacking b.cpu.external Direct.HighCert.Policy.none)
    ⟨trivial,fun _ hp => hp⟩
    (fun st q v mem hq => kf.nmi q hq (ProcessRun.Family.pauseStores st q v mem))).weaken ?_
  intro _ c post
  exact post.2

end Kernel.Proofs.Direct.SlotModel.Selected
