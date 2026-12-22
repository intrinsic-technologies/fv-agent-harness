import Kernel.Proofs.ServiceReplayRx
import Kernel.Proofs.RunIngressInputs
import Kernel.Proofs.RunServiceFields

namespace Kernel.Proofs.Direct.Service.Replay
open X86.Machine Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open RunIngress (RxSqLayout)
openEnaInternals
openEnaReplay
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {cfg : Config} {m : Ram} {s : Step cfg m} {d : Device}

private theorem cleared (t : Step cfg m) (xs : List Nat)
    (small : ∀ k ∈ xs, k + 4 ≤ barSize) :
    xs.foldl (fun a k => Physical.setReg a k 0) (erase t) =
      erase (xs.foldl (fun a k => setReg a k 0) t) := by
  apply List.foldl_rel (r := fun x y => x = erase y) rfl
  rintro k hk _ u rfl
  exact reg u k 0 (small _ hk)

private theorem device (t : Step cfg m) (u : Device) :
    {erase t with nic := u} = erase {t with nic := u} := rfl

theorem eraseIte (p : Prop) [Decidable p] (x y : Step cfg m) :
    erase (if p then x else y) = if p then erase x else erase y := by
  split <;> rfl

private theorem resetEq (t : Step cfg m) (v : Nat) :
    Physical.reset (erase t) v = erase (reset t v) := by
  simp only [Physical.reset,reset,nic,device,eraseIte]
  rw [cleared _ _ (by decide)]
  simp only [reg _ Reg.devSts _ (by decide)]
  rfl

private theorem notifyEq (t : Step cfg m) (v : Nat) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (layout : RxSqLayout t.nic) :
    Physical.ioNotify (erase t) false v = erase (ioNotify t false v) := by
  simp only [Physical.ioNotify,ioNotify,queue,Id.run,pure,Bool.false_eq_true,ite_false,nic,ram]
  cases hq : t.nic.rx with
  | none => rfl
  | some q =>
    dsimp only
    cases hb : q.sqBase with
    | none => rfl
    | some base =>
      obtain ⟨addr,depth⟩ := layout q base hq hb
      have ok : cfg.inDma base (q.depth * 16) = true := by
        rw [addr,depth]
        exact insideDma dma (by decide) (by decide)
      simp only [Option.isNone_some,Bool.false_eq_true,ite_false,ring ok,setQueue,ctrl]
      cases hn : advance q.posted v q.depth with
      | none => rfl
      | some n =>
        dsimp only
        cases (List.range' q.posted n).mapM (fun pos =>
          (readBytes t.ram (ringEntry base q.depth 16 pos) 16).map (fun desc => (pos,desc.data))) with
        | none => dsimp only; repeat' first | rfl | split
        | some pub =>
          dsimp only
          split
          · rfl
          split
          · rfl
          exact (eraseIte _ _ _).symm

private theorem handleEq (t : Step cfg m) (ev : MmioWriteEvent)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (hit : ev.offset ∈ triggers)
    (layout : ev.offset = Reg.rxSqDb → RxSqLayout t.nic) :
    Physical.handle (erase t) ev = erase (handle t ev) := by
  have small : ∀ k ∈ triggers, k + 4 ≤ barSize := by decide
  let u := setReg t ev.offset sentinel.toNat
  have armed : ev.offset = Reg.rxSqDb → RxSqLayout u.nic := by
    simp only [u,setReg,RunService.field_nic]
    exact layout
  simp only [Physical.handle,handle,reg _ _ _ (small _ hit),nic,ram,
    resetEq,ctrl]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · simp only [eraseIte]
  split
  · simp only [eraseIte]
  split
  · exact notifyEq u _ dma (armed (beq_iff_eq.mp (by assumption)))
  cases (setReg t ev.offset sentinel.toNat).nic.tx with
  | none => rfl
  | some q =>
    dsimp only
    cases advance q.head ((setReg t ev.offset sentinel.toNat).nic.ctrl.txTail.getD
      (q.head % 65536)) q.depth <;>
      cases advance q.head ev.value.toNat q.depth <;> simp only [eraseIte]

private theorem resetLayout (h : RxSqLayout s.nic) (v : Nat) :
    RxSqLayout (reset s v).nic := by
  have clear (u : Step cfg m) (offs : List Nat) :
      (offs.foldl (fun a off => setReg a off 0) u).nic = u.nic := by
    apply List.foldlRecOn (motive := fun a : Step cfg m => a.nic = u.nic) _ _ rfl
    intro a prev off _
    rw [setReg,RunService.field_nic,prev]
  simp only [reset]
  split
  · rw [setReg,RunService.field_nic,clear]
    intro q base hq
    contradiction
  split
  · rw [setReg,RunService.field_nic]
    intro q base hq
    contradiction
  · exact h

private theorem publishLayout (h : RxSqLayout s.nic) (v : Nat) :
    RxSqLayout (ioNotify s false v).nic := by
  simp only [ioNotify,queue,Id.run,pure,Bool.false_eq_true,ite_false]
  split
  · rename_i q hq
    repeat' first | with_reducible exact h | split
    intro p base hp hb
    have eq : {q with posted := q.posted + _} = p := Option.some.inj hp
    subst p
    exact h q base hq hb
  · exact h

private theorem eventLayout (h : RxSqLayout s.nic) (ev : MmioWriteEvent) :
    RxSqLayout (handle s ev).nic := by
  have armed : RxSqLayout (setReg s ev.offset sentinel.toNat).nic := by
    rw [setReg,RunService.field_nic]
    exact h
  simp only [handle]
  split
  · exact resetLayout armed _
  repeat' first | with_reducible exact armed | with_reducible exact publishLayout armed _ | split
  all_goals exact armed

theorem captureEq (dma : cfg.dma = c6iMetalLayout.nicDma)
    (sq : ∀ ev ∈ barEvents cfg m, ev.offset = Reg.rxSqDb → RxSqLayout d) :
    (barEvents cfg m).foldl Physical.handle (Kernel.Spec.Ena.beginStep cfg d m) =
      erase (DmaRun.captureStep cfg d m) := by
  suffices h : (barEvents cfg m).foldl Physical.handle (Kernel.Spec.Ena.beginStep cfg d m) =
      erase (DmaRun.captureStep cfg d m) ∧
      (RxSqLayout d → RxSqLayout (DmaRun.captureStep cfg d m).nic) from h.1
  unfold DmaRun.captureStep
  refine List.foldl_rel (r := fun x y => x = erase y ∧ (RxSqLayout d → RxSqLayout y.nic))
    ?_ ?_
  · exact ⟨rfl,id⟩
  rintro ev he _ t ⟨rfl,layout⟩
  obtain ⟨off,hit,eq⟩ := List.mem_filterMap.mp he
  have offset : ev.offset = off := by
    unfold capture at eq
    obtain ⟨_,_,armed⟩ := RxPost.selected eq
    obtain ⟨_,out⟩ := RxPost.passed armed
    rw [← Option.some.inj out]
  exact ⟨handleEq t ev dma (offset.symm ▸ hit)
    (fun door => layout (sq ev he door)),fun h => eventLayout (layout h) ev⟩

end Kernel.Proofs.Direct.Service.Replay
