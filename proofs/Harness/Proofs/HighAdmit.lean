import Harness.Proofs.HighAdmitLoop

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
variable {items : List Item}

variable [StackModel σ] [Separate σ]

theorem projection (h : ProtectedGuarded .send code s t 0x2412) (args : Entry .send s state bs)
    (fit : fits requestMax bs.length) (base : gpr t 12 = Routine.send.input)
    (count : gpr t 14 = word bs.length) (old : Fields t.external state) :
    (eat bs state.projection = none ∧ ProtectedReturns .send s (close state)) ∨
    ∃ u xs, eat bs state.projection = some xs ∧ Flow s t u 0x243c ∧
      gpr u 12 = Routine.send.input ∧ gpr u 13 = word state.projection.length := by
  have small := old.proj.small
  obtain ⟨a,pa,ga⟩ := at2412 (PrivateCursor.start h.toSite) (h.saved.live.read (.inl (.inl (by decide))))
  obtain ⟨b,pb,gb,fb⟩ := at2419 pa
  obtain ⟨c,pc,gc⟩ := at241c pb
  have n : gpr a 13 = word state.projection.length := by
    rw [ga,old.proj.count,widen32 (by omega)]; rfl
  have len : dword a 14 = word32 bs.length := by
    rw [dword,ga]; change (gpr t 14).setWidth 32 = _; rw [count,shrink]
  rw [fb,len,dword,n,shrink,natWord32 args.size,natWord32 (by omega)] at pc
  have hc := (beginFlow h).step pc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
    (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  by_cases lt : bs.length < state.projection.length
  · simp only [lt,decide_true,ite_true] at hc
    exact .inl ⟨short lt,reject hc.toProtectedGuarded⟩
  simp only [lt,decide_false,Bool.false_eq_true,ite_false] at hc
  obtain ⟨d,pd,gd⟩ := at2422 (PrivateCursor.start hc.toSite)
  obtain ⟨e,pe,ge⟩ := at2429 pd
  obtain ⟨f,pf,gf⟩ := at242c pe
  have hf := hc.step pf (by rw [gf,ge,gd]; rfl) (by rw [gf,ge,gd]; rfl)
    (by rw [gf,ge,gd]; rfl) (by rw [gf,ge,gd]; rfl)
  have inputPtr : gpr f 7 = Routine.send.input := by rw [gf,ge,gd,gc,gb,ga]; exact base
  have prior : Static f.external (gpr f 6) state.projection := by
    have loc : gpr f 6 = projectPtr := by rw [gf,ge,gd]; rfl
    rw [loc]
    exact ⟨(hf.fields old).proj.buffer,by change 0x1001666a0 + _ ≤ _; omega⟩
  obtain ⟨g,_,call,ok⟩ := compare hf.toProtectedGuarded (at242f hf.toSite) (xs := bs)
    (by rw [inputPtr]; exact input hf.toWork args fit) prior (Nat.le_of_not_gt lt)
    (by rw [gf,ge,gd,gc,gb]; exact n)
  have hg := hf.libStep call
  obtain ⟨j,pj,gj,fj⟩ := at2434 (PrivateCursor.start hg.toSite)
  obtain ⟨u,pu,gu⟩ := at2436 pj
  rw [fj,ok] at pu
  have hu := hg.sameRegs pu (gu.trans gj)
  by_cases eq : bs.take state.projection.length = state.projection
  case neg =>
    simp only [eq,decide_false,Bool.not_false,ite_true] at hu
    exact .inl ⟨eatNone eq,reject hu.toProtectedGuarded⟩
  simp only [eq,decide_true,Bool.not_true,Bool.false_eq_true,ite_false] at hu
  refine .inr ⟨u,_,eatSome eq,hu,?_,?_⟩
  · rw [gu,gj,call.saved 12 (by decide),gf,ge,gd,gc,gb,ga]; exact base
  rw [gu,gj,call.saved 13 (by decide),gf,ge,gd,gc,gb]; exact n

theorem afterProjection [Helpers] (h : ProtectedGuarded .send code s t 0x243c)
    (args : Entry .send s state (proj ++ xs)) (fit : fits requestMax (proj ++ xs).length)
    (later : state.mode ≠ .first) (b : Batch t.external state items body)
    (base : gpr t 12 = Routine.send.input) (pos : gpr t 13 = word proj.length)
    (mode : dword t 3 = state.mode.word) (count : gpr t 14 = word (proj ++ xs).length) :
    ProtectedReturns .send s (remaining state proj body items xs) := by
  obtain ⟨a,pa,ga⟩ := at243c (PrivateCursor.start h.toSite)
  obtain ⟨c,pc,gc⟩ := at243f pa
  obtain ⟨d,pd,gd⟩ := at2442 pc
  obtain ⟨e,pe,ge⟩ := at2445 pd
  have he := (beginFlow h).step pe (by rw [ge,gd,gc,ga]; rfl) (by rw [ge,gd,gc,ga]; rfl)
    (by rw [ge,gd,gc,ga]; rfl) (by rw [ge,gd,gc,ga]; rfl)
  obtain ⟨f,pf,gf,ff⟩ := at2448 pe (he.saved.live.read (.inl (.inl (by decide))))
  obtain ⟨u,pu,gu⟩ := at244f pf
  have batch := b.pending.count
  unfold batchPtr at batch
  rw [ff,pe.mem,batch,emptyTest b.pending.small] at pu
  simp only [decide_eq_true_eq] at pu
  have hu := (beginFlow h).step pu (by rw [gu,gf,ge,gd,gc,ga]; rfl) (by rw [gu,gf,ge,gd,gc,ga]; rfl)
    (by rw [gu,gf,ge,gd,gc,ga]; rfl) (by rw [gu,gf,ge,gd,gc,ga]; rfl)
  have allBytes : dword t 14 = word32 (proj ++ xs).length := by rw [dword,count,shrink]
  have cursor : gpr u 13 = bump Routine.send.input proj.length := by
    rw [gu,gf,ge,gd,gc,ga]
    change gpr t 13 + gpr t 12 = _
    rw [pos,base,BitVec.add_comm]; rfl
  have size : dword u 15 = word32 xs.length := by
    have last : dword d 15 = word32 (proj ++ xs).length := by
      have same : dword c 14 = dword t 14 := by rw [dword,gc,ga]; rfl
      rw [dword,gd,same,allBytes]; exact low32 _
    have old : dword d 0 = word32 proj.length := by
      rw [dword,gd,gc,ga]
      change ((dword t 13).setWidth 64).setWidth 32 = _
      rw [low32,dword,pos,shrink]
    rw [dword,gu,gf,ge,last,old,List.length_append,BitVec.sub_eq_add_neg,dropLen]; exact low32 _
  have loop : Loop s u (if items = [] then 0x2864 else 0x2455) state items proj body xs :=
    ⟨hu.toProtectedGuarded,args,fit,later,hu.block.batch b,by rw [gu,gf,ge,gd,gc,ga]; exact base,
      by rw [dword,hu.rbx]; exact mode,cursor,size,by rw [dword,hu.r14]; exact allBytes⟩
  by_cases empty : items = []
  · subst items; exact loop.finish args.ro
  rw [ite_eq_right empty] at loop
  exact loop.begin empty

theorem continuation [Helpers] (h : Dispatch s t state bs) (args : Entry .send s state bs)
    (mode : state.mode = .next items) : ProtectedReturns .send s (check state bs) := by
  have later : state.mode ≠ .first := by rw [mode]; intro e; cases e
  have entry := h.toProtectedGuarded
  rw [ite_eq_right later] at entry
  rcases projection entry args h.valid.1 h.ptr h.len h.fields with
    ⟨no,fail⟩ | ⟨u,xs,ok,hu,base,pos⟩
  · rw [checkSplit _ _ h.valid,splitQuery,mode,no]; exact fail
  rw [projectedCheck mode h.valid ok]
  have eq := eat_iff.mp ok
  have fields := hu.fields h.fields
  exact afterProjection hu.toProtectedGuarded (eq ▸ args) (eq ▸ h.valid.1) later
    ⟨fields.seen,fields.pending _ mode,fields.hist⟩ base pos
    (by rw [dword,hu.rbx]; exact h.mode) (by rw [hu.r14,h.len,eq])

theorem check_ret [Helpers] (site : Binary.Site code s 0x23aa) (args : Entry .send s state bs)
    (safe : SafeReturn (stackTop s)) (away : PrivatePC (stackTop s)) :
    ProtectedReturns .send s (check state bs) := by
  rcases start site args safe away with done | ⟨t,h⟩
  · exact done
  rcases h.active with init | ⟨items,mode⟩
  · exact first h args init
  exact continuation h args mode

end

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Admission.Protected

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open History.Machine
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

theorem protectedAdmitWalk (text : ProtectedText) (quote : ProtectedQuoted) : ProtectedAdmitWalk := by
  letI : Admission.Protected.Helpers := ⟨text,quote⟩
  intro s state bs site args ret
  exact Admission.Protected.check_ret site args (by rw [ret]; decide) (by rw [ret]; decide)

end JobChannel.HTTPS.Agent.ServiceElf.Transport
