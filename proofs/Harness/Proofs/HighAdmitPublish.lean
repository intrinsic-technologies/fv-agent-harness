import Harness.Proofs.HighAdmitReturn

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

variable [StackModel σ] [Separate σ]

theorem complete (h : ProtectedGuarded .send code s t 0x2943)
    (ptr : gpr t 13 = providerPtr) (plan : Plan t.external state proj body)
    (projData : Resident t.external projectPtr proj)
    (out : Resident t.external providerPtr (body ++ providerEnd))
    (sz : (body ++ providerEnd).length ≤ 0x400000) : ProtectedReturns .send s (success state proj body) := by
  have ok' : Writable statePtr 4 := .inl (by decide)
  obtain ⟨b,w'⟩ := at2943 h.toSite (h.saved.live.write ok')
  obtain ⟨hb,db,cb⟩ := h.toProtectedWork.store w' ok'
    (by intro j f; right; change 0x100166694 ≤ j ∧ j < 0x100166698 at f
        change 0x100166694 ≤ j ∧ j < 0x1008a7744; omega)
  let range (j : Nat) := 0x100166694 ≤ j ∧ j < 0x100166698
  have d : Delta t.external b.external range := db
  have rep := plan.ready projData d (by unfold Free range; intros; omega)
    (cb (by decide) (by decide))
  have wire : Resident b.external providerPtr (body ++ providerEnd) :=
    d.bytes out (by change 0x100466740 + _ ≤ _; omega)
      (by intro j lo _; change 0x100466740 ≤ j at lo; unfold range; omega)
  have used := plan.hist.move d (by unfold Free range; intros; omega)
  obtain ⟨c,pc,gc⟩ := at294d (PrivateCursor.start hb.toSite)
  obtain ⟨e,pe,ge⟩ := at2952 pc (by
    have l : Layout c.external := pc.mem.symm ▸ hb.saved.live
    exact l.read (.inl (.inl (by decide))))
  obtain ⟨u,pu,gu⟩ := at2958 pe
  have hu := hb.move pu (by rw [gu,ge,gc]; rfl) (by rw [gu,ge,gc]; rfl)
  have endPtr : Routine.send.pointer (body ++ providerEnd) = providerPtr := by
    have nz : body ++ providerEnd ≠ [] := by
      intro eq
      have := congrArg List.length eq
      rw [List.length_append,providerLength] at this
      contradiction
    rw [Routine.pointer,ite_eq_right nz]; rfl
  refine finish hu ?_ ?_ (pu.mem.symm ▸ rep) (pu.mem.symm ▸ wire) sz
  · change gpr u 13 = Routine.send.pointer (body ++ providerEnd)
    rw [endPtr,gu,ge,gc,w'.regs]; exact ptr
  change gpr u 2 = word (body ++ providerEnd).length
  rw [gu,ge,pc.mem,used.count,dword,gc,List.length_append,providerLength]
  change ((Controller.word32 1960 + Controller.word32 body.length).setWidth 64) = _
  rw [BitVec.add_comm,show Controller.word32 body.length + Controller.word32 1960 =
    Controller.word32 (body.length + 1960) from (BitVec.ofNat_add ..).symm]
  exact widen32 (by have := used.small; omega)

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

variable [StackModel σ] [Separate σ]

theorem suffixCopy (h : ProtectedGuarded .send code s t 0x2922) (ro : Constants s.external)
    (plan : Plan t.external state proj body) (data : Resident t.external projectPtr proj)
    (fits : (body ++ providerEnd).length ≤ 0x400000) : ProtectedReturns .send s (success state proj body) := by
  have bound := plan.hist.small
  have size := fits
  rw [List.length_append] at size
  obtain ⟨a,pa,ga⟩ := at2922 (PrivateCursor.start h.toSite) (h.saved.live.read (.inl (.inl (by decide))))
  obtain ⟨b,pb,gb⟩ := at2928 pa
  obtain ⟨d,pd,gd⟩ := at292f pb
  obtain ⟨e,pe,ge⟩ := at2932 pd
  obtain ⟨f,pf,gf⟩ := at2939 pe
  have hf := h.move pf (by rw [gf,ge,gd,gb,ga]; rfl) (by rw [gf,ge,gd,gb,ga]; rfl)
  have dest : gpr f 7 = bump providerPtr body.length := by
    rw [gf,ge,gd,gb,ga,plan.hist.count,widen32 (by omega)]
    change word body.length + providerPtr = _
    rw [BitVec.add_comm]; rfl
  have pos : (gpr f 7).toNat = 0x100466740 + body.length := by
    rw [dest]; exact addr _ _ (by change 0x100466740 + _ < _; omega)
  have src : gpr f 6 = pcAt 0x28a20 := by rw [gf,ge]; rfl
  have fit : Dest (gpr f 7) providerEnd.length := by unfold Dest; omega
  have sep : (gpr f 6).toNat + providerEnd.length ≤ (gpr f 7).toNat := by
    rw [src,providerLength]; change 0x100028a20 + 1960 ≤ _; omega
  obtain ⟨u,hu,call,out⟩ := hf.copy (xs := providerEnd) (at293e hf.toSite)
    (by rw [src]; exact (hf.constants ro).static providerImage) fit (.inl sep)
    (by rw [gf,providerLength]; rfl)
  have plan' := (show Plan f.external state proj body by rw [pf.mem]; exact plan).copy
    call.delta (hf.free 16) (.inr ⟨dest,size⟩)
  have same : Resident u.external projectPtr proj := by
    have small := plan.small
    have depth := hf.free 16
    have addrP : projectPtr.toNat = 0x1001666a0 := rfl
    unfold Space at depth
    exact call.delta.bytes (pf.mem.symm ▸ data) (by omega)
      (by unfold CopyWrites Below Span; intros; omega)
  rw [dest] at out
  exact complete hu ((call.saved 13 (by decide)).trans (by rw [gf,ge,gd,gb]; rfl))
    plan' same (plan'.hist.data.append out) fits

theorem projectionCopy (h : ProtectedGuarded .send code s t 0x290d) (ro : Constants s.external)
    (plan : Plan t.external state proj body) (src : Static t.external Routine.send.input proj)
    (base : gpr t 12 = Routine.send.input) (fits : (body ++ providerEnd).length ≤ 0x400000) :
    ProtectedReturns .send s (success state proj body) := by
  have sz := plan.small
  obtain ⟨a,pa,ga⟩ := at290d (PrivateCursor.start h.toSite) (h.saved.live.read (.inl (.inl (by decide))))
  obtain ⟨b,pb,gb⟩ := at2913 pa
  obtain ⟨d,pd,gd⟩ := at291a pb
  have hd := h.move pd (by rw [gd,gb,ga]; rfl) (by rw [gd,gb,ga]; rfl)
  have dest : gpr d 7 = projectPtr := by rw [gd,gb]; rfl
  have pos : (gpr d 7).toNat = 0x1001666a0 := by rw [dest]; rfl
  have input : gpr d 6 = Routine.send.input := by rw [gd,gb,ga]; exact base
  have goalDest : Dest (gpr d 7) proj.length := by unfold Dest; omega
  have sep : (gpr d 7).toNat + proj.length ≤ (gpr d 6).toNat := by
    rw [input]; change _ ≤ 0x100de7db0; omega
  obtain ⟨u,hu,call,out⟩ := hd.copy (xs := proj) (at291d hd.toSite)
    (by rw [input,pd.mem]; exact src) goalDest (.inr sep)
    (by rw [gd,gb,ga,plan.count,widen32 (by omega)]; rfl)
  have plan' := (show Plan d.external state proj body by rw [pd.mem]; exact plan).copy
    call.delta (hd.free 16) (.inl ⟨dest,rfl⟩)
  rw [dest] at out
  exact suffixCopy hu ro plan' out fits

theorem publication (h : ProtectedGuarded .send code s t 0x28f9) (ro : Constants s.external)
    (plan : Plan t.external state proj body) (src : Static t.external Routine.send.input proj)
    (base : gpr t 12 = Routine.send.input) (used : dword t 0 = word32 body.length) :
    ProtectedReturns .send s (publish state proj body) := by
  obtain ⟨a,pa,ga⟩ := at28f9 (PrivateCursor.start h.toSite)
  obtain ⟨b,pb,gb⟩ := at28fb pa
  obtain ⟨c,pc,gc,fc⟩ := at2901 pb
  obtain ⟨u,pu,gu⟩ := at2907 pc
  have lim := plan.hist.small
  have sum : gpr b 0 = word body.length + 0xffffffffffc007a7 := by
    rw [gb,ga,used,widen32 (by omega)]; rfl
  rw [fc,sum] at pu
  simp only [providerGuard lim,← List.length_append] at pu
  have hu := h.move pu (by rw [gu,gc,gb,ga]; rfl) (by rw [gu,gc,gb,ga]; rfl)
  unfold publish
  split
  · rename_i fit
    simp only [fit,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false] at hu
    exact projectionCopy hu ro (pu.mem.symm ▸ plan) (pu.mem.symm ▸ src)
      (by rw [gu,gc,gb,ga]; exact base) fit
  rename_i no
  simp only [no,not_false_eq_true,decide_true,ite_true] at hu
  exact reject hu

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

theorem firstUpdate [StackModel σ] [Separate σ] (h : ProtectedGuarded .send code s t 0x28ea)
    (ro : Constants s.external) (plan : Plan t.external state proj [])
    (src : Static t.external Routine.send.input proj)
    (data : Resident t.external providerPtr proj) (base : gpr t 12 = Routine.send.input)
    (len : gpr t 14 = word proj.length) : ProtectedReturns .send s (publish state proj proj) := by
  have sz := plan.small
  obtain ⟨a,pa,ga⟩ := at28ea (PrivateCursor.start h.toSite) (h.saved.live.read (.inl (.inl (by decide))))
  obtain ⟨b,pb,gb⟩ := at28f0 pa
  have hb := h.move pb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  have size : dword b 0 = word32 proj.length := by
    have z : dword a 0 = 0 := by rw [dword,ga,plan.hist.count]; rfl
    have n : dword a 14 = word32 proj.length := by
      rw [dword,ga]; change (gpr t 14).setWidth 32 = _
      rw [len,shrink32 (by omega)]
    rw [dword,gb,z,n]; exact (low32 _).trans (BitVec.zero_add _)
  have ok : Writable 0x100466730 4 := .inl (by decide)
  obtain ⟨u,w⟩ := at28f3 hb.toSite (hb.saved.live.write ok)
  obtain ⟨hu,d,val⟩ := hb.store w ok
    (by intro j f; right; change 0x100466730 ≤ j ∧ j < 0x100466734 at f
        change 0x100166694 ≤ j ∧ j < 0x1008a7744; omega) (by decide)
  have ch : Delta t.external u.external (fun j => 0x100466730 ≤ j ∧ j < 0x100466734) :=
    pb.mem ▸ d
  have final : Plan u.external state proj proj := by
    refine ⟨plan.seen.move ch (by unfold Free; intros; omega),
      (ch.load _ _ (by decide) ?_).trans plan.count,sz,⟨(val (by decide) (by decide)).trans size,
      by omega,ch.bytes data ?_ ?_⟩⟩
    · intro j lo hi; change j < 0x1003666a4 at hi; omega
    · change 0x100466740 + _ ≤ _; omega
    intro j lo _; change 0x100466740 ≤ j at lo; omega
  have src' := src.move ch (by intro j lo _; change 0x100de7db0 ≤ j at lo; omega)
  exact publication hu ro final src' (by rw [w.regs,gb,ga]; exact base)
    (by rw [dword,w.regs]; exact size)

variable [StackModel σ] [Separate σ]

theorem firstCopy (h : ProtectedGuarded .send code s t 0x28c1)
    (ro : Constants s.external) (plan : Plan t.external state proj [])
    (src : Static t.external Routine.send.input proj)
    (base : gpr t 12 = Routine.send.input) (zero : gpr t 0 = 0) :
    ProtectedReturns .send s (publish state proj proj) := by
  have sz := plan.small
  obtain ⟨a,pa,ga⟩ := at28c1 (PrivateCursor.start h.toSite) (h.saved.live.read (.inl (.inl (by decide))))
  obtain ⟨b,pb,gb⟩ := at28c8 pa
  obtain ⟨c,pc,gc⟩ := at28cd pb
  obtain ⟨d,pd,gd,fd⟩ := at28d0 pc
  obtain ⟨e,pe,ge⟩ := at28d3 pd
  have len : gpr c 14 = word proj.length := by
    rw [gc,gb,ga,plan.count,widen32 (by omega)]; rfl
  have space : gpr c 1 = 0x400000 := by
    rw [gc,gb,ga]
    change 0x400000#64 - gpr t 0 = _
    rw [zero]; rfl
  have valid : ¬ (0x400000 : Word).toNat < proj.length := by change ¬ 0x400000 < _; omega
  rw [fd,len,space,Controller.natWord (by omega),decide_eq_false valid] at pe
  obtain ⟨f,pf,gf⟩ := at28d5 pe
  obtain ⟨g,pg,gg⟩ := at28dc pf
  obtain ⟨i,pi,gi⟩ := at28df pg
  obtain ⟨j,pj,gj⟩ := at28e2 pi
  have hj := h.move pj (by rw [gj,gi,gg,gf,ge,gd,gc,gb,ga]; rfl)
    (by rw [gj,gi,gg,gf,ge,gd,gc,gb,ga]; rfl)
  have dest : gpr j 7 = providerPtr := by
    rw [gj,gi,gg,gf,ge,gd,gc,gb,ga]
    change providerPtr + gpr t 0 = _
    rw [zero]; rfl
  have source : gpr j 6 = Routine.send.input := by
    rw [gj,gi,gg,gf,ge,gd,gc,gb,ga]; exact base
  have n : gpr j 14 = word proj.length := by rw [gj,gi,gg,gf,ge,gd]; exact len
  obtain ⟨u,hu,call,out⟩ := hj.copy (xs := proj) (at28e5 hj.toSite)
    (by rw [source,pj.mem]; exact src)
    (by rw [dest]; change 0x100166698 ≤ 0x100466740 ∧ 0x100466740 + _ ≤ _; omega)
    (.inr (by rw [source,dest]; change 0x100466740 + _ ≤ 0x100de7db0; omega))
    (by rw [gj,gi,gg,gf,ge,gd]; exact len)
  have pre : Plan j.external state proj [] := by rw [pj.mem]; exact plan
  have next := pre.copy call.delta (hj.free 16) (.inr ⟨by rw [dest]; rfl,
    by change 0 + proj.length ≤ _; omega⟩)
  have step : Static j.external Routine.send.input proj := by rw [pj.mem]; exact src
  have kept := step.move call.delta (by
    have room := hj.free 16
    unfold Space at room
    unfold Free CopyWrites Below Span
    rw [dest]
    change ∀ k, 0x100de7db0 ≤ k → k < 0x100de7db0 + proj.length →
      ¬ (_ ∨ (0x100466740 ≤ k ∧ k < 0x100466740 + proj.length))
    intros; omega)
  rw [dest] at out
  exact firstUpdate hu ro next kept out
    (by rw [call.saved 12 (by decide),gj,gi,gg,gf,ge,gd,gc,gb,ga]; exact base)
    ((call.saved 14 (by decide)).trans n)

theorem publishFromMode (h : ProtectedGuarded .send code s t 0x28b7)
    (ro : Constants s.external) (plan : Plan t.external state proj body)
    (src : Static t.external Routine.send.input proj)
    (base : gpr t 12 = Routine.send.input) (mode : dword t 3 = state.mode.word)
    (first : state.mode = .first → body = []) :
    ProtectedReturns .send s (publish state proj (nextProvider state proj body)) := by
  obtain ⟨a,pa,ga⟩ := at28b7 (PrivateCursor.start h.toSite) (h.saved.live.read (.inl (.inl (by decide))))
  obtain ⟨b,pb,gb,fb⟩ := at28bd pa
  obtain ⟨u,pu,gu⟩ := at28bf pb
  have m : dword a 3 = state.mode.word := by rw [dword,ga]; exact mode
  rw [fb,m] at pu
  have hu := h.move pu (by rw [gu,gb,ga]; rfl) (by rw [gu,gb,ga]; rfl)
  have ptr : gpr u 12 = Routine.send.input := by rw [gu,gb,ga]; exact base
  unfold nextProvider
  split
  · rename_i f
    have no := mt (firstMode state).mp (fun e => e f)
    rw [ite_eq_right no] at hu
    obtain rfl := first f
    exact firstCopy hu ro (pu.mem.symm ▸ plan) (pu.mem.symm ▸ src) ptr
      (by rw [gu,gb,ga,plan.hist.count]; rfl)
  rename_i nf
  rw [ite_eq_left ((firstMode state).mpr nf)] at hu
  exact publication hu ro (pu.mem.symm ▸ plan) (pu.mem.symm ▸ src) ptr
    (by rw [dword,gu,gb,ga,plan.hist.count]; exact low32 _)

end

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission.Protected
