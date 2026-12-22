import Kernel.Proofs.ServiceTailControl

namespace Kernel.Proofs.Direct.Service
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

openEnaInternals

namespace Shadow
variable {cfg : Ena.Config} {d d' : Ena.Device} {m n r : Ram} {s t : Kernel.Proofs.Checked.Ena.Step cfg r}

theorem trigger_bound {k : Nat} (hk : k ∈ triggers) :
    k + 4 ≤ barSize ∧ (k + 4 ≤ Reg.acqTail ∨ Reg.acqTail + 4 ≤ k) := by
  simp only [triggers,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem no_events_iff :
    barEvents cfg m = [] ↔ ∀ k ∈ triggers, capture cfg m k = none := by
  unfold barEvents
  generalize triggers = xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hx : capture cfg m x <;> simp [hx,ih]

theorem events_frame (h : barEvents cfg m = []) (f : Frame (Rest cfg) m n) :
    barEvents cfg n = [] := by
  rw [no_events_iff] at h ⊢
  intro k hk
  have b := trigger_bound hk
  rw [(same_of_rest f b.1 b.2).cap,h k hk]

structure Fixed (cfg : Ena.Config) (d : Ena.Device) (m : Ram) : Prop where
  caps : regCurrent (beginStep cfg d m) Reg.caps = true
  devSts : regCurrent (beginStep cfg d m) Reg.devSts = true
  ver : regCurrent (beginStep cfg d m) Reg.ver = true
  ctrlVer : regCurrent (beginStep cfg d m) Reg.ctrlVer = true

theorem fixed_iff : Fixed cfg d m ↔ regWord cfg m Reg.caps 4 = cfg.caps ∧
    regWord cfg m Reg.devSts 4 = status d ∧
    regWord cfg m Reg.ver 4 = cfg.ver ∧ regWord cfg m Reg.ctrlVer 4 = cfg.ctrlVer :=
  ⟨fun h => ⟨(caps_cur _).mp h.caps,(status_cur _).mp h.devSts,
      (ver_cur _).mp h.ver,(ctrlVer_cur _).mp h.ctrlVer⟩,
   fun h => ⟨(caps_cur _).mpr h.1,(status_cur _).mpr h.2.1,
      (ver_cur _).mpr h.2.2.1,(ctrlVer_cur _).mpr h.2.2.2⟩⟩

theorem Fixed.frame (h : Fixed cfg d m) (cap : Same cfg m n Reg.caps)
    (sts : Same cfg m n Reg.devSts)
    (ver : Same cfg m n Reg.ver) (ctrl : Same cfg m n Reg.ctrlVer) (reset : d'.resetting = d.resetting) :
    Fixed cfg d' n := by
  rw [fixed_iff] at h ⊢
  rw [cap.reg,sts.reg,ver.reg,ctrl.reg,status,reset]
  exact h

theorem Fixed.progress (h : Fixed cfg s.nic s.ram) (p : Progress s t) :
    Fixed cfg t.nic t.ram :=
  h.frame (same_of_rest p.bar (by decide) (by decide))
    (same_of_rest p.bar (by decide) (by decide))
    (same_of_rest p.bar (by decide) (by decide))
    (same_of_rest p.bar (by decide) (by decide)) p.reset

structure Ready (cfg : Ena.Config) (d : Ena.Device) (m : Ram) : Prop where
  events : barEvents cfg m = []
  fixed : Fixed cfg d m
  tail : Safe cfg d m
  current : regCurrent (beginStep cfg d m) Reg.acqTail = true

theorem Ready.frame (h : Ready cfg d m) (p : Frame (PollByte cfg) m n) : Ready cfg d n := by
  have eq (off : Nat) (ho : off ∈ pollWords) : Same cfg m n off :=
    fun i hi => p _ ⟨off,ho,i,hi,rfl⟩
  constructor
  · apply no_events_iff.mpr
    intro k hk
    rw [(eq k (List.mem_append_left _ hk)).cap]
    exact no_events_iff.mp h.events k hk
  · exact h.fixed.frame (eq _ (by decide)) (eq _ (by decide))
      (eq _ (by decide)) (eq _ (by decide)) rfl
  · exact h.tail.frame (eq _ (by decide)) rfl
  · apply (tail_cur _).mpr
    change regWord cfg n Reg.acqTail 4 = 0
    rw [(eq Reg.acqTail (by decide)).reg]
    exact (tail_cur _).mp h.current

theorem Ready.progress (h : Ready cfg s.nic s.ram) (p : Stable s t) :
    Ready cfg t.nic t.ram := by
  refine ⟨events_frame h.events p.progress.bar,h.fixed.progress p.progress,
    p.progress.tail h.tail,?_⟩
  apply (tail_cur _).mpr
  change regWord cfg t.ram Reg.acqTail 4 = 0
  rw [(same_of_full (off := Reg.acqTail) p.bar (by decide)).reg]
  exact (tail_cur _).mp h.current

structure Correct (cfg : Ena.Config) (d : Ena.Device) (m : Ram) : Prop where
  ready : Ready cfg d m
  current : regCurrent (beginStep cfg d m) Reg.acqTail = true

theorem Correct.cpu (h : Correct cfg d m) :
    ramReadU32 m (addr cfg Reg.acqTail) = 0 :=
  (safe_iff _ _ _).mp h.ready.tail h.current

theorem Correct.stage (h : Correct cfg s.nic s.ram) (p : Stage s t) :
    Correct cfg t.nic t.ram := by
  have ready := h.ready.progress p.stable
  exact ⟨ready,ready.current⟩

def repair (s : Kernel.Proofs.Checked.Ena.Step cfg r) (off : Nat) :=
  if regCurrent s off then s else setReg s off (readReg s off)

theorem restore_tail (s : Kernel.Proofs.Checked.Ena.Step cfg r) (h : Ready cfg s.nic s.ram) :
    let t := repair s Reg.acqTail
    Frame (Rest cfg) s.ram t.ram ∧ Correct cfg t.nic t.ram := by
  have eq : repair s Reg.acqTail = s := ite_eq_left h.current
  rw [eq]
  exact ⟨.refl _,h,h.current⟩

theorem restore (s : Kernel.Proofs.Checked.Ena.Step cfg r) (h : Ready cfg s.nic s.ram) :
    let t := repair (repair (repair s Reg.caps) Reg.devSts) Reg.acqTail
    Frame (Rest cfg) s.ram t.ram ∧ Correct cfg t.nic t.ram := by
  have cap : repair s Reg.caps = s := ite_eq_left h.fixed.caps
  have sts : repair s Reg.devSts = s := ite_eq_left h.fixed.devSts
  rw [cap,sts]
  exact restore_tail s h

theorem service_stable (i : Ena.Input) (events : barEvents cfg m = [])
    (fixed : Fixed cfg d m) (tail : regCurrent (beginStep cfg d m) Reg.acqTail = true) :
    Stable (beginStep cfg d m) (applyBar0Writes cfg d m i) := by
  let s := beginStep cfg d m
  let a := finishRx (serviceControl s i) i
  have p := deferred_stable s i
  have after := Fixed.progress (s := s) fixed p.progress
  have current : regCurrent a Reg.acqTail = true := by
    rw [tail_cur,(same_of_full (off := Reg.acqTail) p.bar (by decide)).reg]
    exact (tail_cur _).mp tail
  let z := repair (repair (repair (repair (repair a Reg.ver) Reg.ctrlVer) Reg.caps)
    Reg.devSts) Reg.acqTail
  have eq : z = a := by
    have ver : repair a Reg.ver = a := ite_eq_left after.ver
    have ctrl : repair a Reg.ctrlVer = a := ite_eq_left after.ctrlVer
    have caps : repair a Reg.caps = a := ite_eq_left after.caps
    have sts : repair a Reg.devSts = a := ite_eq_left after.devSts
    unfold z
    rw [ver,ctrl,caps,sts]
    exact ite_eq_left current
  have stable : Stable s (serviceTx z i) := by
    rw [eq]
    exact p.trans ((Stage.refl a).tx i).stable
  unfold applyBar0Writes
  rw [events]
  exact ⟨stable.bar,stable.reset⟩

theorem Ready.io_full (h : Ready cfg d m) (i : Ena.Input) :
    let t := applyBar0Writes cfg d m i
    Frame cfg.bar0Range.contains m t.ram ∧ Correct cfg t.nic t.ram := by
  have p := service_stable i h.events h.fixed h.current
  have ready := Ready.progress (s := beginStep cfg d m) h p
  exact ⟨p.bar,ready,ready.current⟩

theorem Ready.service_full (h : Ready cfg d m) (i : Ena.Input) (f : Option ByteArray) :
    let io := applyBar0Writes cfg d m i
    let out := Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg io.nic io.ram f i
    Frame cfg.bar0Range.contains m out.ram ∧ Correct cfg out.nic out.ram := by
  let io := applyBar0Writes cfg d m i
  have rx := autonomous cfg io.nic io.ram f i
  have out := h.io_full i
  have good := Correct.stage (s := beginStep cfg io.nic io.ram) out.2 rx
  exact ⟨out.1.trans rx.bar,good⟩

theorem Ready.service (h : Ready cfg d m) (i : Ena.Input) (f : Option ByteArray) :
    let io := applyBar0Writes cfg d m i
    let out := Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg io.nic io.ram f i
    Frame (Rest cfg) m out.ram ∧ Correct cfg out.nic out.ram :=
  ⟨(h.service_full i f).1.mono (fun _ hp => hp.1),(h.service_full i f).2⟩

end Shadow

end Kernel.Proofs.Direct.Service
