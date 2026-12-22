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

structure Header (s t : X86.State σ) (state : History.State) (bs : Bytes) : Prop
    extends ProtectedGuarded .send code s t 0x23d7 where
  fields : Accepts state.mode → Fields t.external state
  ptr : gpr t 7 = Routine.send.input
  len : gpr t 14 = word bs.length
  mode : dword t 3 = state.mode.word
  flag : (octet t 0 == 0) = true ↔ ¬ Accepts state.mode

structure Screened (s t : X86.State σ) (state : History.State) (bs : Bytes) : Prop
    extends ProtectedGuarded .send code s t 0x23f7 where
  fields : Fields t.external state
  ptr : gpr t 7 = Routine.send.input
  len : gpr t 14 = word bs.length
  mode : dword t 3 = state.mode.word
  active : Accepts state.mode
  size : fits requestMax bs.length

variable [StackModel σ] [Separate σ]

theorem header (site : Binary.Site code s 0x23aa) (args : Entry .send s state bs)
    (safe : SafeReturn (stackTop s)) (away : PrivatePC (stackTop s)) :
    ∃ t, Header s t state bs := by
  obtain ⟨a,ha,bp⟩ := save site args.start
  obtain ⟨b,pb,gb⟩ := at23b7 (PrivateCursor.start ha.toSite)
  have hb := protectedEnter args found ha pb (by rw [gb,localSP]; exact congrArg (· - 0x48) ha.sp)
    (by rw [gb]; exact bp) safe away
  have depth := args.start.room
  unfold Space at depth
  have rep := args.rep.move ha.delta (by unfold Free Spilled; intros; omega)
  obtain ⟨d,pd,gd⟩ := at23bb (PrivateCursor.start hb.toSite)
  have rd : DataReadable d statePtr 4 :=
    (hb.saved.live.read (x := statePtr) (n := 4) (by unfold Readable Writable statePtr; left; left; decide)).of_external_eq pd.mem
  obtain ⟨e,pe,ge⟩ := at23be pd rd
  obtain ⟨f,pf,gf,ff⟩ := at23c4 pe
  obtain ⟨g,pg,gg⟩ := at23ca pf
  have hg := hb.move pg (by rw [gg,gf,ge,gd]; rfl) (by rw [gg,gf,ge,gd]; rfl)
  have st : memLoad d.external 0x100166694 32 = state.mode.word := by
    rw [pd.mem,pb.mem]; exact rep.state
  have mode : dword e 3 = state.mode.word := by rw [dword,ge,st]; exact low32 _
  have ok : Writable statePtr 4 := .inl (by decide)
  obtain ⟨t,w⟩ := at23cd pg.toSite (hg.saved.live.write ok)
  obtain ⟨work,diff,value⟩ := hg.store w ok (by
    unfold LocalWrite Span Routine.limit
    intro j hz; right
    change 0x100166694 ≤ j ∧ j < 0x1008a7744
    change 0x100166694 ≤ j ∧ j < 0x100166694 + 4 at hz
    omega)
  refine ⟨t,⟨work,value (by decide) (by decide)⟩,?_,?_,?_,?_,?_⟩
  · intro active
    have old : Fields a.external state := rep.fields
      (by rintro bad; simp [Accepts,bad] at active)
      (by rintro bad; simp [Accepts,bad] at active)
    have fg : Fields g.external state := by rw [pg.mem,pb.mem]; exact old
    exact fg.move diff (by
      intro j lo _ hit
      change 0x100166694 ≤ j ∧ j < 0x100166694 + 4 at hit
      omega)
  · rw [w.regs,gg,gf,ge,gd,gb]
    exact (ha.keep _ (by decide) (by decide)).trans args.ptr
  · have ln : dword b 6 = word32 bs.length := by
      rw [dword,gb]
      change (gpr a 6).setWidth 32 = _
      rw [ha.keep 6 (by decide) (by decide)]; exact args.len
    rw [w.regs,gg,gf,ge,gd,ln,widen32 args.size]; rfl
  · rw [dword,w.regs,gg,gf]; exact mode
  · rw [octet,w.regs,gg,ff,mode]
    change ((mergeGPR 8 _ _).setWidth 8 == _) = _ ↔ _
    rw [narrow]; exact modeGuard _

omit [Separate σ] in
theorem screen (h : Header s t state bs) (small : bs.length < 2^32) :
    ProtectedReturns .send s (check state bs) ∨ ∃ u, Screened s u state bs := by
  obtain ⟨a,pa,ga⟩ := at23d7 (PrivateCursor.start h.toSite)
  obtain ⟨b,pb,gb⟩ := at23db pa
  obtain ⟨c,pc,gc⟩ := at23dd pb
  obtain ⟨d,pd,gd,fd⟩ := at23e3 pc
  obtain ⟨e,pe,ge⟩ := at23e9 pd
  have ecx : dword c 1 = (word bs.length + 0xffffffffffffffff).setWidth 32 := by
    rw [dword,gc,gb,ga,h.len]; exact low32 _
  rw [fd,ecx] at pe
  simp only [requestGuard small] at pe
  have he := h.toProtectedGuarded.move pe (by rw [ge,gd,gc,gb,ga]; rfl) (by rw [ge,gd,gc,gb,ga]; rfl)
  have ptr : gpr e 13 = 0 := by rw [ge,gd,gc]; rfl
  have len : gpr e 2 = 0 := by rw [ge,gd,gc,gb,BitVec.xor_self]; rfl
  by_cases sz : fits requestMax bs.length
  case neg =>
    simp only [sz,decide_false,Bool.not_false,ite_true] at he
    rw [check,ite_eq_right (fun v => sz v.1)]
    exact .inl (rejectBoth he ptr len)
  simp only [sz,decide_true,Bool.not_true,Bool.false_eq_true,ite_false] at he
  obtain ⟨f,pf,gf,ff⟩ := at23ef (PrivateCursor.start he.toSite)
  obtain ⟨g,pg,gg⟩ := at23f1 pf
  have al : octet e 0 = octet t 0 := by rw [octet,ge,gd,gc,gb,ga]; rfl
  rw [ff,al] at pg
  have hg := he.move pg (by rw [gg,gf]) (by rw [gg,gf])
  by_cases ok : Accepts state.mode
  case neg =>
    rw [ite_eq_left (h.flag.mpr ok)] at hg
    rw [check_inactive _ _ ok]
    exact .inl (rejectBoth hg (by rw [gg,gf,ptr]) (by rw [gg,gf,len]))
  rw [ite_eq_right (fun e => h.flag.mp e ok)] at hg
  have fields : Fields g.external state := by rw [pg.mem,pe.mem]; exact h.fields ok
  refine .inr ⟨g,hg,fields,?_,?_,?_,ok,sz⟩
  · rw [gg,gf,ge,gd,gc,gb,ga]; exact h.ptr
  · rw [gg,gf,ge,gd,gc,gb,ga]; exact h.len
  · rw [dword,gg,gf,ge,gd,gc,gb,ga]; exact h.mode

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

structure Dispatch (s t : X86.State σ) (state : History.State) (bs : Bytes) : Prop
    extends ProtectedGuarded .send code s t (if state.mode = .first then 0x27e0 else 0x2412) where
  fields : Fields t.external state
  ptr : gpr t 12 = Routine.send.input
  len : gpr t 14 = word bs.length
  mode : dword t 3 = state.mode.word
  active : Accepts state.mode
  valid : fits requestMax bs.length ∧ Harness.text bs = true

variable [StackModel σ] [Separate σ]

theorem utf [helpers : Helpers] (h : Screened s t state bs) (args : Entry .send s state bs) :
    ProtectedReturns .send s (check state bs) ∨ ∃ u, Dispatch s u state bs := by
  obtain ⟨a,pa,ga⟩ := at23f7 (PrivateCursor.start h.toSite)
  obtain ⟨b,pb,gb⟩ := at23fa pa
  have hb := h.toProtectedGuarded.move pb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  have src : Static b.external (gpr b 7) bs := by
    have ptr : gpr b 7 = Routine.send.input := by rw [gb,ga]; exact h.ptr
    rw [ptr]; exact input hb.toWork args h.size
  have len : dword b 6 = word32 bs.length := by
    have v : dword a 14 = word32 bs.length := by
      rw [dword,ga]; change (gpr t 14).setWidth 32 = _
      rw [h.len,shrink32 args.size]
    rw [dword,gb,v]; exact low32 _
  obtain ⟨d,call,val⟩ := hb.scan helpers.text (at23fd hb.toSite) src len args.size
  have hd := hb.lib call (by decide)
  have fields := fieldsLib hb.toWork (pb.mem.symm ▸ h.fields) call.delta
  have mode : dword d 3 = state.mode.word := by
    rw [dword,call.saved 3 (by decide),gb,ga]; exact h.mode
  obtain ⟨e,pe,ge,fe⟩ := at2402 (PrivateCursor.start hd.toSite)
  obtain ⟨f,pf,gf⟩ := at2404 pe
  rw [fe,dword,val] at pf
  have hf := hd.same pf (gf.trans ge)
  cases good : Harness.text bs with
  | false =>
    rw [good] at hf
    rw [check,ite_eq_right (by intro v; rw [good] at v; exact Bool.false_ne_true v.2)]
    exact .inl (reject hf)
  | true =>
    rw [good] at hf
    obtain ⟨g,pg,gg,fg⟩ := at240a (PrivateCursor.start hf.toSite)
    obtain ⟨u,pu,gu⟩ := at240c pg
    have same : dword f 3 = dword d 3 := by rw [dword,gf,ge]; rfl
    rw [fg,same,mode] at pu
    have hu := hf.same pu (gu.trans gg)
    have eq : (if (state.mode.word == 0) then 0x27e0 else 0x2412 : Nat) =
        (if state.mode = .first then 0x27e0 else 0x2412 : Nat) := by cases state.mode <;> rfl
    rw [eq] at hu
    refine .inr ⟨u,hu,?_,?_,?_,?_,h.active,h.size,good⟩
    · rw [pu.mem,pf.mem]; exact fields
    · rw [gu,gg,gf,ge,call.saved 12 (by decide),gb,ga]; exact h.ptr
    · rw [gu,gg,gf,ge,call.saved 14 (by decide),gb,ga]; exact h.len
    · rw [dword,gu,gg,gf,ge]; exact mode

theorem start [Helpers] (site : Binary.Site code s 0x23aa) (args : Entry .send s state bs)
    (safe : SafeReturn (stackTop s)) (away : PrivatePC (stackTop s)) :
    ProtectedReturns .send s (check state bs) ∨ ∃ u, Dispatch s u state bs := by
  obtain ⟨t,h⟩ := header site args safe away
  rcases screen h args.size with done | ⟨u,p⟩
  · exact .inl done
  exact utf p args

end

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission.Protected
