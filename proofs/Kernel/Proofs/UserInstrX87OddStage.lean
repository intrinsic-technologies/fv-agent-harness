import Kernel.Proofs.FxStateUserInstrAfter
import Kernel.Proofs.FxStateUserInstrRead
import Kernel.Proofs.FxStateUserInstrLoad
import Kernel.Proofs.UserAccessChain
import Kernel.Proofs.UserAccessMoveReg
import Kernel.Proofs.UserInstrHint

namespace Kernel.Proofs.Direct.UserInstr.X87Odd
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Fx
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

theorem storeBytes_append (a b : UserAccess.Stores) (bus : Uart.Bus) :
    UserAccess.storeBytes (a ++ b) bus = UserAccess.storeBytes b (UserAccess.storeBytes a bus) := by
  unfold UserAccess.storeBytes
  exact List.foldl_append

theorem stops {err : Prefix.Error} (h : UserAccess.DataFault err) : Stops err := by
  obtain ⟨info,rfl,vec⟩ := h
  refine .trap info ?_
  rcases vec with h|h|h|h <;> rw [h] <;> decide

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {esc keep : Bool} {c : Instruction_Context}
  {ip : Addr} {x : BitVec 8} {n j : Nat}

def Stage (_op : Opcode i s esc c ip x n j keep) (t : BusCpu) (e : MemEffect) (m : Action Unit) :
    Prop :=
  ∀ z, Prefix.Variant i s z →
    (decoder esc ip c).run (afterFetches z n) = some (m.run (assign (e.apply z) t))

structure Good (i : Fin 16) (s t : BusCpu) (e : MemEffect) : Prop where
  safe : SafeFlags s.RFLAGS t.RFLAGS
  mx : KeepsMX s t
  confined : UserAccess.Confined i e.stores

def loaded (e : MemEffect) : MemEffect := ⟨e.oracle,"load" :: e.events,e.stores⟩

def stored (e : MemEffect) (ops : UserAccess.Stores) : MemEffect :=
  ⟨e.oracle,"store" :: e.events,e.stores ++ ops⟩

variable {op : Opcode i s esc c ip x n j keep} {t : BusCpu} {e : MemEffect}

theorem Selected.addr {k : Nat} {m : BitVec 2} {rm : BitVec 3}
    {cont : Prefix.AddressResult → Action Unit}
    (sel : Selected op k (Effective_Address c.address_size c m rm 1 (BitVec.add ip 2#64) >>= cont))
    (d : DecoderState inst i s) (extra : OperandState s) (md : m ≠ 3) :
    PathReplay i s ∨ ∃ off seg next rip rsp a l, Canonical next ∧
      (∀ q, ∃ p, UserAccess.SegmentOK seg q p) ∧
      Handle_RIP_Relative_Address c.address_size rip off next = .ok a ∧
      Selected op l (cont (off,seg,next,rip,rsp)) := by
  obtain ⟨r,l,bad,good,ea⟩ := d.address op.legacy k (BitVec.add ip 2#64) m rm 1 md
  cases r with
  | error err =>
    refine .inl (op.fetchError d l (bad err rfl) ?_)
    intro z v
    rw [sel z v]
    exact congrArg some (specM_bind_run_error _ _ (ea z v))
  | ok p =>
    obtain ⟨off,seg,next,rip,rsp⟩ := p
    obtain ⟨which,t,ht,eq⟩ := good _ _ _ _ _ rfl
    have can : Canonical next := by
      rw [eq]
      change Canonical (ip + BitVec.ofNat 64 2 + BitVec.ofNat 64 t)
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact Canonical.next (op.low d) (by omega)
    obtain ⟨a,run⟩ := Prefix.Legacy.relative op.legacy rip off next
    refine .inr ⟨off,seg,next,rip,rsp,a,l,can,extra.segment d op.legacy which,run,?_⟩
    intro z v
    rw [sel z v]
    exact congrArg some (specM_bind_run _ _ (ea z v))

theorem Selected.step {k : Nat} {α : Type} {a : Action α} {cont : α → Action Unit}
    (sel : Selected op k (a >>= cont)) (y : α) (run : ∀ X, a.run X = (.ok y,X)) :
    Selected op k (cont y) := by
  intro z v
  rw [sel z v,specM_bind_run _ _ (run _)]

theorem Stage.start {k : Nat} {m : Action Unit} (sel : Selected op k m) :
    Stage op (afterFetches s k) (noData (afterFetches s k)) m := by
  intro z v
  rw [sel z v]
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

omit inst in
theorem Good.start (i : Fin 16) (s : BusCpu) (k : Nat) :
    Good i s (afterFetches s k) (noData (afterFetches s k)) :=
  ⟨.refl _,id,noData_confined i _⟩

theorem Stage.step {α : Type} {a : Action α} {k : α → Action Unit}
    (stage : Stage op t e (a >>= k)) (y : α) (run : ∀ X, a.run X = (.ok y,X)) :
    Stage op t e (k y) := by
  intro z v
  rw [stage z v,specM_bind_run _ _ (run _)]

theorem Stage.sets {m : Action Unit} {target : Addr} (d : DecoderState inst i s)
    (stage : Stage op t e m) (good : Good i s t e) (body : Sets target m)
    (next : Canonical target) : PathReplay i s :=
  body.afterRead op d t e good.safe good.mx good.confined next stage

theorem Stage.uniform {α : Type} {a : Action α} {k : α → Action Unit}
    (d : DecoderState inst i s) (stage : Stage op t e (a >>= k)) (good : Good i s t e)
    (u : Uniform a)
    (cont : ∀ y t', Good i s t' e → t'.Next_IP = t.Next_IP → Stage op t' e (k y) → PathReplay i s) :
    PathReplay i s := by
  have en : Enabled (assign s t) :=
    ⟨d.hardware.machine.cr0,d.hardware.machine.cr4,d.hardware.flat,d.hardware.machine.lma⟩
  have q : Preserves (withNextIP s t.Next_IP) (assign s t) := ⟨rfl,rfl,good.safe,good.mx⟩
  obtain ⟨r,t',post,run⟩ := u _ en
  cases post with
  | @done y t' p =>
    refine cont y t' ⟨good.safe.trans p.flags,fun h => p.mxcsr (good.mx h),good.confined⟩ p.next ?_
    intro z v
    rw [stage z v]
    obtain ⟨st,b,es,_,rfl⟩ := v
    have h2 := congrArg (fun w => overlay w (e.apply (perturb s st b es))) p.regs
    exact congrArg some ((specM_bind_run _ _ ((run _).trans (congrArg (Prod.mk _) h2.symm))))
  | @failed err t' cause p =>
    refine ((RegExit.failed cause p).before q).afterRead op d e good.confined
      (fun h => by cases h) ?_
    intro z v
    rw [stage z v]
    obtain ⟨st,b,es,_,rfl⟩ := v
    exact congrArg some (specM_bind_run_error _ _ (run _))
  | @simd t' p =>
    refine ((RegExit.simd p).before q).afterRead op d e good.confined
      (fun h => by cases h) ?_
    intro z v
    rw [stage z v]
    obtain ⟨st,b,es,_,rfl⟩ := v
    exact congrArg some (specM_bind_run_error _ _ (run _))

theorem Stage.finish {m : Action Unit} (d : DecoderState inst i s)
    (stage : Stage op t e m) (good : Good i s t e) (body : Uniform m)
    (next : Canonical t.Next_IP) : PathReplay i s :=
  body.afterRead op d t e good.safe good.mx good.confined next stage

theorem Stage.next {k : Unit → Action Unit} {a : Addr}
    (stage : Stage op t e (modify (fun st => {st with Next_IP := a}) >>= k)) :
    Stage op {t with Next_IP := a} e (k ()) := by
  intro z v
  rw [stage z v]
  rfl

omit inst in
theorem Good.next (good : Good i s t e) (a : Addr) : Good i s {t with Next_IP := a} e :=
  ⟨good.safe,good.mx,good.confined⟩

theorem accessAt (d : DecoderState inst i s) (good : Good i s t e) :
    UserAccess.AccessState inst i (assign (e.apply s) t) := by
  have base : UserAccess.AccessState inst i s := UserAccess.moveAccess d
  have eff : UserAccess.AccessState inst i (e.apply s) :=
    base.update rfl (good.confined.protectedFrame s.external)
      (good.confined.backed s.external base.backed)
  have h := eff.hardware
  exact ⟨⟨h.root,⟨⟨h.machine.cr0,h.machine.pat,h.machine.deft,h.machine.fixed,h.machine.base,
      h.machine.mask⟩,h.machine.env,h.machine.cr4,h.machine.nxe,h.machine.lme,h.machine.lma,
      h.machine.cr3⟩,h.focus,⟨h.tables.gdtr,h.tables.idtr,h.tables.tr,h.tables.ldtr,
      h.tables.installed⟩,h.flat,h.cpl,h.debug⟩,eff.holes,eff.backed⟩

omit inst in
theorem variantAt (good : Good i s t e) {z : BusCpu} (v : Prefix.Variant i s z) :
    Prefix.Variant i (assign (e.apply s) t) (assign (e.apply z) t) := by
  obtain ⟨st,b,es,ha,rfl⟩ := v
  have rep := good.confined.replay s st b es
  exact UserAccess.variantReplay ⟨(List.append_assoc _ _ _).symm,rfl,rep.uart,rep.stores,
    rep.bytes⟩ ha

theorem Stage.fault (op : Opcode i s esc c ip x n j keep) {T : BusCpu} {err : Prefix.Error}
    (d : DecoderState inst i s)
    (good : Good i s T e) (cause : Stops err)
    (run : ∀ z, Prefix.Variant i s z →
      (decoder esc ip c).run (afterFetches z n) = some (.error err,assign (e.apply z) T)) :
    PathReplay i s := by
  refine fault_replay op d.ready T e false good.safe good.mx good.confined cause ?_
  intro z v
  rw [run z v]
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

theorem Stage.read {seg : Segment} {off a : Addr} {N : Nat} {ty : Memory_Access_Type}
    {k : BitVec N → Action Unit} (d : DecoderState inst i s)
    (stage : Stage op t e (Logical_Mem_Read seg off N ty .Normal_Alignment false >>= k))
    (good : Good i s t e) (hs : UserAccess.SegmentOK seg off a) (w : UserAccess.Width N)
    (valid : ty = .Memory_Read ∨ ty = .Memory_Read_Modify_Write)
    (cont : ∀ v, Stage op (dataAccess t "load") (loaded e) (k v) → PathReplay i s) :
    PathReplay i s := by
  have acc := accessAt d good
  rcases UserAccess.read acc.hardware acc.holes acc.backed hs w .Normal_Alignment ty valid false
      (by intro bad; cases bad) (by intro bad; cases bad) with ⟨err,fault,run⟩ | ⟨v,run⟩
  · refine Stage.fault op (T := afterFetches t 1) d ⟨good.safe,good.mx,good.confined⟩ (stops fault) ?_
    intro z vz
    rw [stage z vz,specM_bind_run_error _ _ (run _ (variantAt good vz))]
    obtain ⟨_,_,_,_,rfl⟩ := vz
    rfl
  · refine cont v ?_
    intro z vz
    rw [stage z vz,specM_bind_run _ _ (run _ (variantAt good vz))]
    obtain ⟨_,_,_,_,rfl⟩ := vz
    rfl

omit inst in
theorem Good.load (good : Good i s t e) : Good i s (dataAccess t "load") (loaded e) :=
  ⟨good.safe,good.mx,good.confined⟩

theorem Stage.writable {seg : Segment} {off a : Addr} {N : Nat}
    {k : Unit → Action Unit} (d : DecoderState inst i s)
    (stage : Stage op t e (Check_Logical_Address_Is_Writable seg off N .Normal_Alignment >>= k))
    (good : Good i s t e) (hs : UserAccess.SegmentOK seg off a) (w : UserAccess.Width N)
    (cont : Stage op (afterFetches t 1) e (k ()) → PathReplay i s) : PathReplay i s := by
  have acc := accessAt d good
  obtain ⟨r,bad,run⟩ := UserAccess.writable acc.hardware acc.holes acc.backed hs w .Normal_Alignment
  cases r with
  | error err =>
    refine Stage.fault op (T := afterFetches t 1) d ⟨good.safe,good.mx,good.confined⟩
      (stops (bad err rfl)) ?_
    intro z vz
    rw [stage z vz,specM_bind_run_error _ _ (run _ (variantAt good vz))]
    obtain ⟨_,_,_,_,rfl⟩ := vz
    rfl
  | ok u =>
    refine cont ?_
    intro z vz
    rw [stage z vz,specM_bind_run _ _ (run _ (variantAt good vz))]
    obtain ⟨_,_,_,_,rfl⟩ := vz
    rfl

theorem Stage.write {seg : Segment} {off a : Addr} {N : Nat} {val : BitVec N}
    {k : Unit → Action Unit} (d : DecoderState inst i s)
    (stage : Stage op t e (Logical_Mem_Write (size := N) seg off val .Normal_Alignment false false
      .Memory_Type_Unknown false >>= k))
    (good : Good i s t e) (hs : UserAccess.SegmentOK seg off a) (w : UserAccess.Width N)
    (cont : ∀ ops, Good i s (dataAccess t "store") (stored e ops) →
      Stage op (dataAccess t "store") (stored e ops) (k ()) → PathReplay i s) :
    PathReplay i s := by
  have acc := accessAt d good
  rcases UserAccess.write acc.hardware acc.holes acc.backed hs w val .Normal_Alignment false false
      .Memory_Type_Unknown false with ⟨err,fault,run⟩ | ⟨ops,hc,run⟩
  · refine Stage.fault op (T := afterFetches t 1) d ⟨good.safe,good.mx,good.confined⟩ (stops fault) ?_
    intro z vz
    rw [stage z vz,specM_bind_run_error _ _ (run _ (variantAt good vz))]
    obtain ⟨_,_,_,_,rfl⟩ := vz
    rfl
  · have conf : UserAccess.Confined i (stored e ops).stores := fun p hp =>
      (List.mem_append.mp hp).elim (good.confined p) (hc p)
    refine cont ops ⟨good.safe,good.mx,conf⟩ ?_
    intro z vz
    rw [stage z vz,specM_bind_run _ _ (run _ (variantAt good vz))]
    obtain ⟨st,b,es,_,rfl⟩ := vz
    have eq : UserAccess.afterStore (assign (e.apply (perturb s st b es)) t) ops =
        assign ((stored e ops).apply (perturb s st b es)) (dataAccess t "store") := by
      first
        | (simp only [stored,MemEffect.apply,storeBytes_append]; done)
        | (simp only [stored,MemEffect.apply,storeBytes_append]; rfl)
        | (simp only [UserAccess.afterStore,stored,MemEffect.apply,storeBytes_append]; rfl)
    rw [eq]

omit inst in
theorem Uniform.fst (x : BitVec 80) : Uniform (Instructions.Operations.FST x) := by
  unfold Instructions.Operations.FST
  refine Uniform.getThen _ (fun _ _ => rfl) (fun st => ?_)
  simp only [stdZero_eq_pure (size := 6) (by decide),pure_bind]
  repeat' first
  | with_reducible refine Uniform.bind ?_ (fun _ => ?_)
  | with_reducible refine Uniform.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Uniform.pure _
  | with_reducible exact Uniform.empty 0 (by decide)
  | with_reducible exact Uniform.indefinite
  | with_reducible exact Uniform.unmasked _

end Kernel.Proofs.Direct.UserInstr.X87Odd
