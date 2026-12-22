import Kernel.Proofs.RoleLoaderJournalBuffers
import Kernel.Proofs.RoleLoaderStackJournal
import Kernel.Proofs.UserCopyRunBootSuccess

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RoleLoader.Journal
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.PageTable
open UserCopy Registry.PC.High
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {w : InitialWorld} {r : Role} {i : Fin 16} {m : Ram} {va len q ret : Addr}
  {x t : View} {D : Addr → Prop} {J : Addr → UInt8 → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem copy_to_stack (hw : valid w) (pages : StackPages i 256 m) (fit : OnStack va len)
    (src : ArgBuffer q len) :
    ∃ steps, ∀ {D J s ret x}, Bulk.Request m true i va len s ret x → x.regs[2] = q →
      Present x.ram → UserState.Tree x.ram i → UserRun.SlotBacked x.ram i →
      HighCert.Protects w J → (∀ a v, (c6iMetalLayout.slotRange i).contains a → J a v) →
      Guard w D (StackJournal i J) steps x (fun y =>
        Bulk.Success true i va q len s ret x y ∧ Present y.ram) := by
  have ne : len ≠ 0 := by
    intro eq
    have pos := fit.2.1
    rw [eq] at pos
    exact (Nat.lt_irrefl 0) pos
  obtain ⟨steps,run⟩ := Guard.guarded_success hw ne (pages.access fit)
  refine ⟨steps,?_⟩
  intro D J s ret x req arg pres tree back safe log
  have off : HighCert.OffKey w q len.toNat :=
    HighCert.OffKey.low hw (Nat.le_trans src.2 (by decide))
  refine Guard.present (run (k := q) (q := q) req arg
    (src.buffers pres tree back req.lo req.hi) off (StackJournal.protects (i := i) safe) ?_) pres
  intro a v written
  change HighCopy.RxLog x.ram i va q len.toNat a v at written
  exact StackJournal.of_rx tree fit log (q := q) written

theorem place_buffer (hw : valid w) (pages : StackPages r.slot 256 m)
    (fit : OnStack va len) (src : ArgBuffer q len) (low : ret.toNat < 2^30)
    (safe : HighCert.Protects w J) (log : ∀ a v, (c6iMetalLayout.slotRange r.slot).contains a → J a v) :
    ∃ steps, ∀ {D} {x y : View}, StackState w r x y.ram → StackCopy r.slot va q len ret y →
      Frame (SlotInit.pages r.slot) m y.ram →
      Guard w D (StackJournal r.slot J) steps y (CopiedBuffer w r x va q len ret y) := by
  obtain ⟨steps,run⟩ := copy_to_stack hw pages fit src
  refine ⟨steps,?_⟩
  intro D x y a call frame
  have req := call.request low a.data.layout frame
  have mem := a.data.memory
  have trace := run (D := D) req call.src a.data.present
    (mem.toSlotMemory.tree _) (mem.backed _) safe log
  exact trace.weaken fun _ pair => placed a call pair.1 pair.2

theorem name_stage (hw : valid w) (h : MappedRole w r x t)
    (safe : HighCert.Protects w J) (log : ∀ p v, (c6iMetalLayout.slotRange r.slot).contains p → J p v) :
    ∃ steps, Guard w D (StackJournal r.slot J) steps t (fun z =>
      NamePlaced w r x z ∧ Frame (SlotInit.pages r.slot) t.ram z.ram) := by
  have fit : OnStack 0x103fefff0 (bump (r.nameSize+1)) := by unfold OnStack; cases r <;> decide
  have src : ArgBuffer 0x210b20 (bump (r.nameSize+1)) := by unfold ArgBuffer; cases r <;> decide
  obtain ⟨n,run⟩ := place_buffer (ret := 0x201797) hw h.pages fit src (by decide) safe log
  refine ⟨9+(n+2),?_⟩
  refine (Guard.ofGuard (name_request h)).bind (k := n+2) ?_
  rintro y ⟨a,call,ptr,frame⟩
  exact (run a call frame).bind fun _ out => Guard.ofGuard (name_copied a ptr frame out)

theorem vector_stage (hw : valid w) (pages : StackPages r.slot 256 m)
    (safe : HighCert.Protects w J) (log : ∀ a v, (c6iMetalLayout.slotRange r.slot).contains a → J a v) :
    ∃ steps, ∀ {D} {x y : View}, NamePlaced w r x y → Frame (SlotInit.pages r.slot) m y.ram →
      Guard w D (StackJournal r.slot J) steps y (fun z =>
        VectorPlaced w r x z ∧ Frame (SlotInit.pages r.slot) m z.ram) := by
  have fit : OnStack 0x103feffc0 48 := by unfold OnStack; decide
  have src : ArgBuffer 0x211c20 48 := by unfold ArgBuffer; decide
  obtain ⟨n,run⟩ := place_buffer (ret := 0x20195e) hw pages fit src (by decide) safe log
  refine ⟨37+n,?_⟩
  intro D x y a frame
  refine (Guard.ofGuard (vector_request a frame)).bind (k := n) ?_
  rintro t ⟨state,call,tables,mem⟩
  apply (run state call tables).weaken
  intro z out
  exact ⟨vector_placed out mem,tables.trans ((copy_kept out.copy).mono fun _ =>
    StackKeep.pages r.slot)⟩

end Kernel.Proofs.Direct.RoleLoader.Journal
