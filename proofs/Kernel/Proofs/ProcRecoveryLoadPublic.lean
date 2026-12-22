import Kernel.Proofs.ProcRecoveryLoadRows
import Kernel.Proofs.ProcRecoveryValidatePublic

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open UserMap Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def headerCount (m : Ram) (info : Addr) := (memLoad m (info+16) 32).toNat

def cost (i : Fin 16) (m : Ram) (info : Addr) :=
  15 + (rowsCost i m (headerCount m info) 0 m + 10)

structure BootPost (i : Fin 16) (s info : Addr) (x z : View) : Prop where
  pc : z.pc = 0x2016fd
  sp : z.regs[4] = s+16
  result : z.regs[0] = 0
  bx : z.regs[3] = x.regs[3]
  bp : z.regs[5] = x.regs[5]
  r12 : z.regs[12] = x.regs[12]
  r13 : z.regs[13] = x.regs[13]
  r14 : z.regs[14] = x.regs[14]
  r15 : z.regs[15] = x.regs[15]
  frame : Frame (outside i s) x.ram z.ram
  space : Space i z.ram
  image : UserState.Image x.ram → UserState.Image z.ram
  tables : Frame UserState.Protected (finalTable i x.ram (headerCount x.ram info) 0 x.ram) z.ram
  prior : ∀ va, Small va → Mapped x.ram i va → Mapped z.ram i va

variable {i : Fin 16} {s src info : Addr} {x y z u : View}
  {w : InitialWorld} {D : Addr → Prop} {r : RoleLoader.Role} {m t : Ram}

theorem Caller.initial (h : Caller i s src info x) :
    Frame (fun p => ¬ Window (s.toNat-112) 120 p) x.ram (started s src info x) := by
  have := h.low
  have addr : (s-40).toNat = s.toNat-40 := h.below 40 (by decide)
  refine ((UserCopy.saved_frame h.saved x).mono ?_).trans ((started_frame h).mono ?_)
  · intro p hp bad
    unfold Window at hp bad
    omega
  · intro p hp bad
    unfold locals Window at bad
    unfold Window at hp
    omega

theorem Caller.startFrame (h : Caller i s src info x) :
    Frame (outside i s) x.ram (started s src info x) := by
  have := h.low
  refine h.initial.mono ?_
  intro p hp bad
  have := hp.1
  unfold Window at this bad
  omega

theorem Caller.rowInput (h : Caller i s src info x) (d : Source.Module w r src x.ram) :
    RowInput w r i s src info x.ram (started s src info x) :=
  ⟨h.space.localWrite h h.initial,h.localTables h.initial,h.moduleFrame h.startFrame d,
    (started_fields h).1,(started_fields h).2⟩

theorem Caller.returns (h : Caller i s src info x)
    (fr : Frame (rowKeep i s) (started s src info x) t) : UserCopy.Words (s-40) 0x2016fd x t := by
  have := h.low
  have addr : (s-40).toNat = s.toNat-40 := h.below 40 (by decide)
  refine h.words.frame h.saved (((started_frame h).mono ?_).trans (fr.mono ?_))
  · intro p hp bad
    unfold locals Window at bad
    unfold Window at hp
    omega
  · intro p hp
    right
    unfold Window at hp
    unfold work spills statusWords Window
    omega

theorem Caller.headerRows (h : Caller i s src info x) :
    ValidatedPhdrs x.ram (headerCount x.ram info) (elfSrcSize x.ram src) ∧
    memLoad x.ram (info+16) 32 = BitVec.ofNat 32 (headerCount x.ram info) := by
  obtain ⟨n,rows,eq,_⟩ := h.count
  have := rows.2.1
  have val : headerCount x.ram info = n := by
    rw [headerCount,eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [val]
  exact ⟨rows,eq⟩

theorem finish (h : Caller i s src info x)
    (done : RowsExit i s (started s src info x)
      (finalTable i x.ram (headerCount x.ram info) 0 x.ram) y) :
    Cert 10 y (BootPost i s info x) := by
  refine (leave h done.pc done.sp (h.returns done.delta.frame)).weaken fun z e => ?_
  have tables := h.localTables h.initial
  refine ⟨e.pc,e.sp,e.ax,e.bx,e.bp,e.r12,e.r13,e.r14,e.r15,?_,?_,?_,?_,?_⟩ <;> rw [e.mem]
  · exact h.startFrame.trans done.delta.outside
  · exact done.delta.space
  · exact fun im => done.delta.image (im.frame tables)
  · exact done.delta.tables
  · exact fun va small old => done.delta.prior va small
      (old.frame small (tables.mono fun p hp => .inl (UserState.pages_area i p hp)))

theorem bootPublic (hw : valid w) (h : Caller i s src info x) (d : Source.Module w r src x.ram) :
    HighCert.PublicTrack w D (journal i) (cost i x.ram info) x (BootPost i s info x) := by
  unfold cost
  refine (HighCert.PublicTrack.ofDirect (enter h)).bind ?_
  rintro y ⟨head,mem⟩
  have pre := h.rowInput d
  have frame := h.startFrame
  rw [← mem] at pre frame
  obtain ⟨rows,count⟩ := h.headerRows
  refine (iterateRows hw h pre head rows count frame rows.1 _ (Nat.zero_add _)).bind
    fun z done => ?_
  rw [mem] at done
  exact .ofDirect (finish h done)

end Kernel.Proofs.Direct.ProcRecovery.Load
