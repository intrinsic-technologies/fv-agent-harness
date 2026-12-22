import Kernel.Proofs.RoleLoaderExecInodeARound
import Kernel.Proofs.RoleLoaderExecInodeRow
import Kernel.Proofs.RoleLoaderExecInodeShort

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.ElfLoader Kernel.Proofs.KernelObjects.Ramfs UserMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure IRowInputG (w : InitialWorld) (i : Fin 16) (s src info : Addr) (n : Nat) (zb : Bool)
    (table m : Ram) (x0 : View) : Prop where
  space : Space i m
  tables : Frame UserState.Protected table m
  rs : ∀ y : View, y.ram = m → SlotModel.FsRun.Read.Source w y n
  ino : memLoad m (src+4) 32 = BitVec.ofNat 32 n
  kind : elfSrcKind m src ≠ 0
  sizeEq : zb = false → elfSrcSize m src = inoSize m n
  zero : zb = true → inoSize m n = 0
  size0 : inoSize m n = inoSize x0.ram n
  blk0 : ∀ k, k < 2048 → inoBlk m n k = inoBlk x0.ram n k
  source : memLoad m (s-56) 64 = src
  dest : memLoad m (s-72) 64 = info

variable {i : Fin 16} {s src info : Addr} {n j nr : Nat} {zb : Bool}
  {x y z x0 : View} {w : InitialWorld} {D : Addr → Prop} {m a b q : Ram}

theorem IRowInputG.after (h : Caller i s src info x) (p : IRowInputG w i s src info n zb a m x0)
    (f : Delta i s m b q) : IRowInputG w i s src info n zb b q x0 := by
  have := h.low
  have := h.stack
  have := h.dest
  have := h.high
  have := BootPT.slot_bounds i
  have := count_nat i
  have : 47 * 2^30 ≤ (c6iMetalLayout.slotBase i).toNat := (c6iMetalLayout_slotBounds i).1
  have nb : n < 256 := (p.rs {x with ram := m} rfl).bound
  have out := f.outside
  have table : ∀ addr : Addr, 0x222ae0 ≤ addr.toNat → addr.toNat < 0x629300 → outside i s addr := by
    intro addr lo hi
    unfold outside entries data Window
    omega
  have src2 : ∀ addr, SlotModel.FsRun.Read.SourceBytesOutsideProcesses addr → outside i s addr := by
    intro addr hp
    rcases hp with hp | ⟨lo,hi⟩ | ⟨lo,hi⟩ | pool
    · unfold Window at hp
      unfold outside entries data Window
      omega
    · unfold outside entries data Window
      omega
    · exact table addr lo hi
    · have lo := Nat.le_trans
        (show 2^32 ≤ Kernel.Spec.Layout.c6iMetalLayout.ramfsPool.base.toNat by decide) pool.1
      have hi : addr.toNat < 47 * 2^30 := Nat.lt_of_lt_of_le pool.2 (by decide)
      unfold outside entries data Window
      omega
  have desc := h.descriptorFrame out
  have region := h.srcRange
  have sizeQ : inoSize q n = inoSize m n := by
    have ia := inodeAddr_toNat nb
    have e : (inodeAddr n + 8).toNat = 0x222ae0 + 8296*n + 8 := by
      rw [show (8 : Addr) = BitVec.ofNat 64 8 from rfl,addr_sum _ _ (by rw [ia]; omega),ia]
    unfold inoSize
    apply out.load
    exact ⟨by rw [e]; omega,by rw [e]; omega,fun p lo hi => table p (by omega) (by omega)⟩
  have blkQ : ∀ k, k < 2048 → inoBlk q n k = inoBlk m n k := by
    intro k hk
    have ba := blkAddr_toNat nb hk
    unfold inoBlk
    apply out.load
    exact ⟨by rw [ba]; omega,by rw [ba]; omega,fun p lo hi => table p (by omega) (by omega)⟩
  have descIn : Inside (Window src.toNat 24) src 24 := ⟨region.1,region.2.1,fun _ l u => ⟨l,u⟩⟩
  refine ⟨f.space,f.tables,?_,?_,?_,?_,?_,sizeQ.trans p.size0,fun k hk => (blkQ k hk).trans (p.blk0 k hk),
    (f.frame.load (n := 64) (h.rowWord 56 (by decide))).trans p.source,
    (f.frame.load (n := 64) (h.rowWord 72 (by decide))).trans p.dest⟩
  · intro y hy
    apply SlotModel.FsRun.Read.Source.frameOutsideProcesses (p.rs {y with ram := m} rfl)
    rw [hy]
    exact out.mono src2
  · exact (desc.load (n := 32) (descIn.sub 4 4 (by decide))).trans p.ino
  · have kd : elfSrcKind q src = elfSrcKind m src := by
      unfold elfSrcKind
      exact desc.load (n := 32) ⟨by have := region.1; omega,region.2.1,fun _ l u => ⟨l,by omega⟩⟩
    rw [kd]
    exact p.kind
  · intro hz
    rw [size_frame desc region.2.1 region.1,sizeQ]
    exact p.sizeEq hz
  · intro hz
    rw [sizeQ]
    exact p.zero hz

theorem IRowInputG.spill (h : Caller i s src info x) (p : IRowInputG w i s src info n zb a m x0)
    {q : Ram} (fr : Frame (fun u => ¬ spills s u) m q) : Delta i s m a q :=
  localDelta h p.space p.tables (fr.mono fun _ no hit => no (.inl hit))

theorem MapExit.prepareG (h : Caller i s src info x) (p : IRowInputG w i s src info n zb a m x0)
    (v : PhdrValid m (phAt j) (elfSrcSize m src))
    (post : MapExit i s (firstPage m j) (Check.endVal m (phAt j)) b y z)
    (prior : Delta i s m a y.ram) (f : Fields s j m y.ram)
    (ns : 0 < (phFilesz m (phAt j)).toNat → zb = false) :
    Delta i s m b (errorMem s z.ram) ∧ IPreparedG w i s src n j m (errorMem s z.ram) x0 := by
  have := h.low
  have er := errorFrame h z.ram
  have init := localDelta h post.change.space post.change.tables
    (er.mono (fun _ no hit => no (.inr (.inl hit))))
  have all := (prior.trans post.change.delta).trans init
  have now := p.after h all
  refine ⟨all,now.space,now.rs,now.ino,now.kind,fun pos => now.sizeEq (ns pos),?_,f.frame h ?_,now.source,?_,
    now.size0,now.blk0⟩
  · rw [size_frame (h.descriptorFrame all.outside) h.srcRange.2.1 h.srcRange.1]
    exact v
  · refine (post.change.frame.mono ?_).trans (er.mono ?_)
    · intro addr hp
      right
      unfold spills Window at hp
      unfold Window
      omega
    · intro addr hp bad
      unfold spills Window at hp
      unfold Window at bad
      omega
  · intro done more
    obtain ⟨small,mapped⟩ := post.current v more
    exact ⟨small,init.prior _ small mapped⟩

theorem MapExit.prepareS (h : Caller i s src info x) (p : IRowInputG w i s src info n zb a m x0)
    (v : PhdrValid m (phAt j) (elfSrcSize m src))
    (post : MapExit i s (firstPage m j) (Check.endVal m (phAt j)) b y z)
    (prior : Delta i s m a y.ram) (f : Fields s j m y.ram)
    (sz : zb = true) :
    Delta i s m b (errorMem s z.ram) ∧ IPreparedS w i s src n j m (errorMem s z.ram) x0 := by
  have := h.low
  have er := errorFrame h z.ram
  have init := localDelta h post.change.space post.change.tables
    (er.mono (fun _ no hit => no (.inr (.inl hit))))
  have all := (prior.trans post.change.delta).trans init
  have now := p.after h all
  refine ⟨all,now.space,now.rs,now.ino,now.kind,now.zero sz,?_,f.frame h ?_,now.source,?_,
    now.size0,now.blk0⟩
  · rw [size_frame (h.descriptorFrame all.outside) h.srcRange.2.1 h.srcRange.1]
    exact v
  · refine (post.change.frame.mono ?_).trans (er.mono ?_)
    · intro addr hp
      right
      unfold spills Window at hp
      unfold Window
      omega
    · intro addr hp bad
      unfold spills Window at hp
      unfold Window at bad
      omega
  · intro done more
    obtain ⟨small,mapped⟩ := post.current v more
    exact ⟨small,init.prior _ small mapped⟩

structure ShortPost (i : Fin 16) (s info : Addr) (x z : View) : Prop where
  pc : z.pc = 0x2016fd
  sp : z.regs[4] = s+16
  result : z.regs[0] = enoexec
  bx : z.regs[3] = x.regs[3]
  bp : z.regs[5] = x.regs[5]
  r12 : z.regs[12] = x.regs[12]
  r13 : z.regs[13] = x.regs[13]
  r14 : z.regs[14] = x.regs[14]
  r15 : z.regs[15] = x.regs[15]
  frame : Frame (outside i s) x.ram z.ram
  space : Space i z.ram
  image : UserState.Image x.ram → UserState.Image z.ram
  prior : ∀ va, Small va → Mapped x.ram i va → Mapped z.ram i va

theorem ShortExit.post (h : Caller i s src info x) {u v : View}
    (d : Delta i s (started s src info x) b (shortMem s u.ram)) (e : ShortExit s x u v) :
    ShortPost i s info x v := by
  have tables := h.localTables h.initial
  have mem := e.mem
  refine ⟨e.pc,e.sp,e.ax,e.bx,e.bp,e.r12,e.r13,e.r14,e.r15,?_,?_,?_,?_⟩ <;> rw [mem]
  · exact h.startFrame.trans d.outside
  · exact d.space
  · exact fun im => d.image (im.frame tables)
  · exact fun va small old => d.prior va small
      (old.frame small (tables.mono fun p hp => .inl (UserState.pages_area i p hp)))

def shortSegCost (i : Fin 16) (x0 : View) (n : Nat) (m : Ram) (j : Nat) (a : Ram) :=
  15 + (charge i (pageCount m j) (firstPage m j) a +
    (3 + shortRoundCost x0 n (phVa m (phAt j)) (phMemsz m (phAt j)) (phFilesz m (phAt j))
      (phOff m (phAt j))))

def oneShortCost (i : Fin 16) (x0 : View) (n : Nat) (m : Ram) (j : Nat) (a : Ram) :=
  4 + shortSegCost i x0 n m j a

end Kernel.Proofs.Direct.ProcRecovery.Load
