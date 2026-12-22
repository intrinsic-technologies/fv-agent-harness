import Kernel.Proofs.SlotModelTrapPause

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Trap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {a b c d : PlatformState} {o r : StepObs} {n : Nat} {x : View} {Q : View → Prop}

theorem afterPausesWith {P : Check} {R : Resume.Post} (handler : Handler w e sig)
    (h : Ready w e b) (back : UserRun.TrapBacked b.cpu.external) (seg : Segments b) (text : inText b.cpu.RIP)
    (check : ∀ k a c o, Edge e sig k a c o → Interruption w e sig k a c o → P k a c o)
    (step : ∀ {k a}, i ≤ k → Span e sig (Interruption w e sig) i b k a →
      Ready w e a → UserRun.TrapBacked a.cpu.external → Segments a → Kept b a → DataKept b a → Caches b a → Matches (view b) (view a) →
      Frame (Resume.StableByte w) b.cpu.external a.cpu.external →
      ¬ Resume.Pending (raiseSignal (sig k) a) →
      ∃ c o, Edge e sig k a c o ∧ P k a c o ∧ R (k+1) c ∧ Resume.Carries sig k a c) :
    Resume.PlanCost e sig P 1 i b R := by
  refine Live.single (G := Resume.Eligible sig)
    (I := fun k a => Span e sig (Interruption w e sig) i b k a ∧ Ready w e a ∧
        UserRun.TrapBacked a.cpu.external ∧ Segments a ∧ Kept b a ∧ DataKept b a ∧ Caches b a ∧ Matches (view b) (view a) ∧
        Frame (Resume.StableByte w) b.cpu.external a.cpu.external)
    ⟨.zero _ _,h,back,seg,.refl _,.refl _,.refl _,.refl _,.refl _⟩ ?_ ?_
  · rintro k a le _ ⟨path,ha,ba,sa,kept,data,cache,mt,hf⟩ blocked
    have raised := ha.raise (sig k)
    exact step le path ha ba sa kept data cache mt hf (fun p => blocked ⟨p,raised.free,raised.run.movss⟩)
  · rintro k a _ _ ⟨path,ha,ba,sa,kept,data,cache,mt,hf⟩ go
    have ip : a.cpu.RIP = b.cpu.RIP := mt.pc
    obtain ⟨_,d,c,o,r,p⟩ := handler ha sa (ip.symm ▸ text) go
    exact ⟨_,c,p.detour.map check,⟨path.trans p.detour.span,p.ready,p.backing ba,p.segments,
      kept.trans p.kept,data.trans p.data,cache.trans p.caches,mt.trans p.matchesView,
      hf.trans p.trip.restore.frame⟩,p.consumes⟩

def Cursor (w : InitialWorld) (e : PlatformEnv) (b : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Segments c ∧ Kept b c ∧
        DataKept b c ∧ Caches b c ∧ ∃ x, Cert n x Q ∧ Matches x (view c)

theorem normal :
    Resume.Normal e sig (Checked w e sig) (Resume.Eligible sig) (Cursor w e b Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k a ⟨h,ba,seg,kept,data,cache,x,proof,mt⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op site hpc guard cont =>
    have raised := h.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have atSite : a.cpu.RIP = pc := mt.pc.trans hpc
    obtain ⟨guard',eq⟩ := site.stable mt guard
    obtain ⟨c,o,edge,ret,post,bc,res,carry⟩ :=
      ordinary (op := op) h ba clear (atSite.symm ▸ site) guard'
    rw [eq] at res
    exact ⟨n,c,o,rfl,edge,.inr ⟨op,ret⟩,
      ⟨post,bc,ret.segments seg,kept.trans ret.kept,
        data.trans ret.data,cache.trans ret.caches,_,cont _,(mt.apply _).trans res⟩,carry⟩

theorem pauses (handler : Handler w e sig) :
    Resume.Pauses e sig (Checked w e sig) (Resume.Eligible sig) (Cursor w e b Q)
      (fun n => n = 0) := by
  rintro n k a ⟨h,ba,seg,kept,data,cache,x,proof,mt⟩ more go
  have ip : inText a.cpu.RIP := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ =>
      have atSite : a.cpu.RIP = pc := mt.pc.trans hpc
      rw [atSite]
      exact site.bytes.1
  obtain ⟨_,d,c,o,r,p⟩ := handler h seg ip go
  exact ⟨_,c,p.detour.map (fun _ _ _ _ _ hi => .inl hi),
    ⟨p.ready,p.backing ba,p.segments,kept.trans p.kept,data.trans p.data,
      cache.trans p.caches,x,proof,mt.trans p.matchesView⟩,p.consumes⟩

theorem followWith (handler : Handler w e sig) (h : Ready w e b) (back : UserRun.TrapBacked b.cpu.external) (seg : Segments b)
    (proof : Cert n x Q) (mt : Matches x (view b)) :
    Resume.PlanCost e sig (Checked w e sig) n i b
      (fun _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Segments c ∧ Kept b c ∧
        DataKept b c ∧ Caches b c ∧ ∃ y, Q y ∧ Matches y (view c)) := by
  have start : Cursor w e b Q n i b := ⟨h,back,seg,.refl _,.refl _,.refl _,x,proof,mt⟩
  refine .segment (Inv := Cursor w e b Q) (G := Resume.Eligible sig) (Next := fun n m => n = m+1)
    (Done := fun n => n = 0) start normal (pauses handler) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,bc,sc,kept,data,cache,y,fin,my⟩
  cases fin with
  | done result => exact ⟨post,bc,sc,kept,data,cache,y,result,my⟩

end Kernel.Proofs.Direct.SlotModel.Trap
