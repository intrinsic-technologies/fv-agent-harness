import Harness.Proofs.HighAdmitPublish

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission.Protected
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ServiceElf.Transport (ProtectedWalk SafeReturn)
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {r : Routine} {state : History.State} {v : History.State × Bytes} {pc : Nat}
open _root_.JobChannel.Harness
variable {proj body tail : Bytes}
variable {pat : Bytes} {p : Word}

variable [StackModel σ] [Separate σ]

theorem compare (h : ProtectedGuarded .send code s t pc)
    (push : DataWritable t (pushAddr t) 8 → ∃ u, CertPush t u 0x9e (pcAt j))
    (src : Static t.external (gpr t 7) xs) (patSrc : Static t.external (gpr t 6) pat)
    (enough : pat.length ≤ xs.length) (count : gpr t 2 = word pat.length)
    (target : (pcAt j).toNat < 0x100100000 := by decide)
    (safe : SafeReturn (pcAt j) := by decide)
    (away : PrivatePC (pcAt j) := by decide) :
    ∃ u, ProtectedGuarded .send code s u j ∧ ProtectedCallResult code t u j (Below t 16) ∧
      (dword u 0 == 0) = decide (xs.take pat.length = pat) := by
  have len : (xs.take pat.length).length = pat.length := by rw [List.length_take]; omega
  obtain ⟨u,call,ok⟩ := h.compare push (takeStatic src pat.length) patSrc (by rw [len,count]) len target safe away
  refine ⟨u,h.lib call (by decide),call,Bool.eq_iff_iff.mpr ?_⟩
  rw [beq_iff_eq,decide_eq_true_eq]; exact ok

theorem literalCall (h : ProtectedGuarded .send code s t pc)
    (push : DataWritable t (pushAddr t) 8 → ∃ u, CertPush t u 0x9e (pcAt j))
    (ro : Constants s.external) (src : Static t.external (gpr t 7) xs) (pin : RoSlice n pat)
    (ptr : gpr t 6 = pcAt n) (enough : pat.length ≤ xs.length) (count : gpr t 2 = word pat.length)
    (target : (pcAt j).toNat < 0x100100000 := by decide)
    (safe : SafeReturn (pcAt j) := by decide)
    (away : PrivatePC (pcAt j) := by decide) :
    ∃ u, ProtectedGuarded .send code s u j ∧ ProtectedCallResult code t u j (Below t 16) ∧
      (dword u 0 == 0) = decide (xs.take pat.length = pat) := by
  have patSrc : Static t.external (gpr t 6) pat := by
    rw [ptr]; exact (h.constants ro).static pin
  exact compare h push src patSrc enough count target safe away

end

section
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {r : Routine} {state : History.State} {v : History.State × Bytes} {pc : Nat}
open _root_.JobChannel.Harness
variable {proj body tail : Bytes}

structure Rest (s t : X86.State σ) (pc : Nat) (state : History.State) (proj body tail : Bytes) : Prop
    extends ProtectedGuarded .send code s t pc where
  seen : Seen t.external state.seen
  hist : HistoryBytes t.external body
  first : state.mode = .first → body = []
  src : Static t.external Routine.send.input (proj ++ tail)
  small : (proj ++ tail).length ≤ 0x200000
  base : gpr t 12 = Routine.send.input
  mode : dword t 3 = state.mode.word
  ptr : gpr t 13 = bump Routine.send.input proj.length
  len : dword t 15 = word32 tail.length

variable [StackModel σ] [Separate σ]

theorem trailer (h : Rest s t 0x288e state proj body tail) (ro : Constants s.external)
    (count : memLoad t.external 0x1003666a0 32 = word32 proj.length)
    (long : controllerEnd.length ≤ tail.length) :
    ProtectedReturns .send s (suffixResult state proj body tail) := by
  have sz := h.small
  rw [List.length_append] at sz
  have plan : Plan t.external state proj body := ⟨h.seen,count,by omega,h.hist⟩
  obtain ⟨a,pa,ga⟩ := at288e (PrivateCursor.start h.toSite)
  obtain ⟨b,pb,gb⟩ := at2895 pa
  obtain ⟨c,pc,gc⟩ := at289a pb
  have hc := h.toProtectedGuarded.move pc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  obtain ⟨d,hd,call,ok⟩ := literalCall hc (at289d hc.toSite) ro (xs := tail)
    (by have p : gpr c 7 = bump Routine.send.input proj.length := by rw [gc,gb,ga]; exact h.ptr
        rw [p,pc.mem]; exact tailStatic h.src)
    controllerImage (by rw [gc,gb,ga]; rfl) long (by rw [gc,gb,controllerLength]; rfl)
  obtain ⟨e,pe,ge⟩ := at28a2 (PrivateCursor.start hd.toSite)
  obtain ⟨f,pf,gf,ff⟩ := at28a5 pe
  obtain ⟨g,pg,gg⟩ := at28a7 pf
  have eax : dword e 0 = dword d 0 := by rw [dword,ge]; rfl
  rw [ff,eax,ok] at pg
  have hg := hd.move pg (by rw [gg,gf,ge]; rfl) (by rw [gg,gf,ge]; rfl)
  have z : gpr g 13 = 0 := by rw [gg,gf,ge,BitVec.xor_self]; rfl
  unfold suffixResult
  by_cases same : tail.take controllerEnd.length = controllerEnd
  case neg =>
    have ne : tail ≠ controllerEnd := by intro bad; exact same (by rw [bad,List.take_length])
    rw [ite_eq_right ne]
    simp only [same,decide_false,Bool.not_false,ite_true] at hg
    exact rejectPtr hg z
  simp only [same,decide_true,Bool.not_true,Bool.false_eq_true,ite_false] at hg
  obtain ⟨i,pi,gi⟩ := at28a9 (PrivateCursor.start hg.toSite)
  obtain ⟨j,pj,gj,fj⟩ := at28ae pi
  obtain ⟨u,pu,gu⟩ := at28b5 pj
  have size : dword i 15 = word32 tail.length := by
    rw [dword,gi,gg,gf,ge]
    change (gpr d 15).setWidth 32 = _
    rw [call.saved 15 (by decide),gc,gb,ga]; exact h.len
  have eq : (dword i 15 == 0x748) = decide (tail.length = controllerEnd.length) := by
    rw [size,controllerLength]; exact sameSize (by omega) (by decide)
  rw [fj,eq] at pu
  have hu := hg.move pu (by rw [gu,gj,gi]; rfl) (by rw [gu,gj,gi]; rfl)
  by_cases len : tail.length = controllerEnd.length
  case neg =>
    rw [ite_eq_right (fun e => len (congrArg List.length e))]
    simp only [len,decide_false,Bool.not_false,ite_true] at hu
    exact rejectBoth hu (by rw [gu,gj,gi]; exact z) (by rw [gu,gj,gi]; rfl)
  have equal : tail = controllerEnd := by rw [← len,List.take_length] at same; exact same
  rw [ite_eq_left equal]
  simp only [len,decide_true,Bool.not_true,Bool.false_eq_true,ite_false] at hu
  have puPlan : Plan u.external state proj body := by
    rw [pu.mem,pg.mem]; exact (show Plan c.external state proj body from pc.mem.symm ▸ plan).stack
      call.delta (hc.free 16)
  have src : Static c.external Routine.send.input proj := pc.mem.symm ▸ head h.src
  refine publishFromMode hu ro puPlan ?_ ?_ ?_ h.first
  · rw [pu.mem,pg.mem]; exact src.below call.delta (hc.free 16)
  · rw [gu,gj,gi,gg,gf,ge]
    change gpr d 12 = _
    rw [call.saved 12 (by decide),gc,gb,ga]; exact h.base
  rw [dword,gu,gj,gi,gg,gf,ge]
  change (gpr d 3).setWidth 32 = _
  rw [call.saved 3 (by decide),gc,gb,ga]; exact h.mode

theorem suffix (h : Rest s t 0x2864 state proj body tail) (ro : Constants s.external)
    (len : dword t 14 = word32 (proj ++ tail).length) :
    ProtectedReturns .send s (suffixResult state proj body tail) := by
  have sz := h.small
  rw [List.length_append] at sz
  obtain ⟨a,pa,ga⟩ := at2864 (PrivateCursor.start h.toSite)
  have n : dword a 14 = word32 proj.length := by
    rw [dword,ga,len,h.len,List.length_append]
    have eq : Controller.word32 (proj.length + tail.length) - Controller.word32 tail.length =
        Controller.word32 proj.length := by
      unfold Controller.word32
      rw [BitVec.ofNat_add,BitVec.add_sub_cancel]
    rw [eq]; exact low32 _
  have ha := h.toProtectedGuarded.move pa (by rw [ga]; rfl) (by rw [ga]; rfl)
  have ok : Writable 0x1003666a0 4 := .inl (by decide)
  obtain ⟨b,w⟩ := at2867 ha.toSite (ha.saved.live.write ok)
  obtain ⟨hb,d,val⟩ := ha.store w ok
    (by intro j f; right; change 0x1003666a0 ≤ j ∧ j < 0x1003666a4 at f
        change 0x100166694 ≤ j ∧ j < 0x1008a7744; omega) (by decide)
  have ch : Delta t.external b.external (fun j => 0x1003666a0 ≤ j ∧ j < 0x1003666a4) :=
    pa.mem ▸ d
  obtain ⟨c,pc,gc,fc⟩ := at286e (PrivateCursor.start hb.toSite)
  obtain ⟨u,pu,gu⟩ := at2875 pc
  have tailLen : dword b 15 = word32 tail.length := by rw [dword,w.regs,ga]; exact h.len
  rw [fc,tailLen,natWord32 (by omega)] at pu
  have hu := hb.same pu (gu.trans gc)
  by_cases lt : tail.length < 0x748
  · have ne : tail ≠ controllerEnd := by intro e; rw [e,controllerLength] at lt; omega
    simp only [lt,decide_true,Bool.not_true,Bool.false_eq_true,ite_false] at hu
    rw [suffixResult,ite_eq_right ne]
    exact reject hu
  simp only [lt,decide_false,Bool.not_false,ite_true] at hu
  refine trailer ⟨hu,?_,?_,h.first,?_,h.small,?_,?_,?_,?_⟩ ro ?_ (by rw [controllerLength]; omega)
  · rw [pu.mem]; exact h.seen.move ch (by unfold Free; intros; omega)
  · rw [pu.mem]; exact h.hist.move ch (by unfold Free; intros; omega)
  · rw [pu.mem]; exact h.src.move ch (by intro j lo _; change 0x100de7db0 ≤ j at lo; omega)
  · rw [gu,gc,w.regs,ga]; exact h.base
  · rw [dword,gu,gc,w.regs,ga]; exact h.mode
  · rw [gu,gc,w.regs,ga]; exact h.ptr
  · rw [dword,gu,gc]; exact tailLen
  rw [pu.mem,val (by decide) (by decide),n]

end

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission.Protected
