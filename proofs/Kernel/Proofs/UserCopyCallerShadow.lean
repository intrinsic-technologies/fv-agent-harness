import Kernel.Proofs.UserCopyCaller
import Kernel.Proofs.HighCertShadow

namespace Kernel.Proofs.Direct.CopyGuard
open X86.Machine Kernel.Spec.Platform Kernel.Spec.World
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {i : Fin 16} {x y : View} {w : InitialWorld}

theorem Entry.transfer (h : Entry i x) (eq : Direct.Matches x y)
    (more : ∀ p, (peek x.ram p).isSome → (peek y.ram p).isSome) : Entry i y := by
  have layout : Frame Direct.UserMap.layoutArea x.ram y.ram := by
    refine eq.mem.mono ?_
    intro p hp
    right; right; left
    unfold Direct.UserMap.layoutArea Window at hp
    unfold inData
    omega
  have pages : Frame (SlotInit.pages i) x.ram y.ram :=
    eq.mem.mono fun p hp => Inputs.tables (UserState.pages_area i p hp)
  have back : UserRun.SlotBacked x.ram i → UserRun.SlotBacked y.ram i :=
    fun b p hp => more p (b p hp)
  cases h with
  | @bulk m wr va len s ret req buf =>
    refine .bulk (m := m) (wr := wr) (va := va) (len := len) (s := s) (ret := ret)
      ⟨⟨eq.pc.trans req.pc,by rw [eq.regs,req.sp],req.stack,?_,req.target⟩,
        by rw [eq.regs,req.procArg],?_,by rw [eq.regs,req.size],req.data.frame layout,
        req.frame.trans pages,req.lo,req.hi⟩ ?_
    · exact (eq.mem.load (n := 64) ((req.stack.sub 72 8 (by decide)).mono
        fun _ hp => SlotModel.Workspace.input hp)).trans req.fetch
    · simpa only [Direct.UserCopy.Bulk.user,eq.regs] using req.start
    · intro ne ok
      obtain ⟨q,b,t⟩ := buf ne ok
      refine ⟨q,⟨b.tree.frame pages,back b.backed,?_,b.stable,b.spill,b.apart,b.fixed⟩,?_⟩
      · simpa only [Direct.UserCopy.Bulk.user,eq.regs] using b.kernel.keep more
      · rw [eq.regs]
        exact t
  | @string s ret req target =>
    refine .string (s := s) (ret := ret)
      ⟨⟨⟨req.data.lo,req.data.hi,req.data.layout.frame layout,req.data.tree.frame pages⟩,
        back req.backed,req.high,?_,?_,?_⟩,eq.pc.trans req.pc,by rw [eq.regs,req.sp],req.area,
        ?_,req.target,by rw [eq.regs,req.proc],?_⟩ ?_
    · rw [eq.regs]; exact req.dst
    · rw [eq.regs]; exact req.spill
    · rw [eq.regs]; exact req.fixed
    · exact (eq.mem.load (n := 64) ((req.area.sub 56 8 (by decide)).mono
        fun _ hp => SlotModel.Workspace.input hp)).trans req.fetch
    · rw [eq.regs]; exact req.output
    · rw [eq.regs]; exact target

theorem Entry.shadow (h : Entry i x) (sh : Direct.HighCert.Shadow w x y) (hw : valid w) :
    Entry i y := by
  apply h.transfer (sh.direct hw)
  intro p hp
  have off : ¬ w.inPayload 3 p := by
    intro hit
    rw [sh.absent _ hit] at hp
    contradiction
  rw [sh.mem _ off]
  exact hp

end Kernel.Proofs.Direct.CopyGuard
