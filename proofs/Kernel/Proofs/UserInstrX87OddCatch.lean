import Kernel.Proofs.UserInstrX87OddDDMemory

namespace Kernel.Proofs.Direct.UserInstr.X87Odd
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open Fx
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option backward.isDefEq.lazyWhnfCore false
set_option pp.structureInstances false

theorem specM_tryCatch_run_error' {exception σ α : Type} (a : X86.Runtime.SpecM exception σ α)
    (handler : X86.Runtime.Error exception → X86.Runtime.SpecM exception σ α)
    {s t : σ} {e : X86.Runtime.Error exception} (h : a.run s = (.error e, t)) :
    (tryCatch a handler).run s = (handler e).run t := by
  simp only [tryCatch, tryCatchThe, MonadExceptOf.tryCatch, ExceptT.tryCatch,
    ExceptT.run, ExceptT.mk, Bind.bind, StateT.bind] at *
  rw [h]

def Total {α : Type} (m : Action α) : Prop :=
  ∀ s, Enabled s → ∃ v t, Preserves s t ∧ ∀ z, m.run (overlay s z) = (.ok v,overlay t z)

variable {α β : Type} {mm : Action α} {kk : α → Action β}

theorem Total.pure (x : α) : Total (pure x : Action α) :=
  fun s _ => ⟨x,s,.refl _,fun _ => rfl⟩

theorem Total.bind (a : Total mm) (b : ∀ x, Total (kk x)) : Total (mm >>= kk) := by
  intro s hs
  obtain ⟨v,t,p,run⟩ := a s hs
  obtain ⟨w,u,q,run'⟩ := b v t (p.enabled hs)
  exact ⟨w,u,p.trans q,fun z => (specM_bind_run _ _ (run z)).trans (run' z)⟩

theorem Total.ite (p : Prop) [Decidable p] {x y : Action α}
    (hx : p → Total x) (hy : ¬p → Total y) : Total (if p then x else y) := by
  split
  · exact hx (by assumption)
  · exact hy (by assumption)

theorem Total.getThen (f : BusCpu → Action α) (same : ∀ s z, f (overlay s z) = f s)
    (body : ∀ s, Total (f s)) : Total (get >>= f) := by
  intro s hs
  obtain ⟨v,t,p,run⟩ := body s s hs
  refine ⟨v,t,p,fun z => ?_⟩
  change (f (overlay s z)).run (overlay s z) = _
  rw [same,run]

theorem Total.unspecified (size : Int) (ok : 0 ≤ size) :
    Total (X86.UNSPECIFIED (size := size) : Action (Runtime.Bits size)) := by
  intro s _
  refine ⟨(s.oracle.take size.toNat).1,{s with oracle := (s.oracle.take size.toNat).2},
    ⟨rfl,rfl,.refl _,id⟩,?_⟩
  intro z
  rw [unspecified_run,ite_eq_left ok]
  rfl

theorem Total.fswBit (j : Nat) (v : BitVec 1) :
    Total (_root_.modify fun s => {s with FP87_Status := Runtime.setSlice s.FP87_Status j 1 v}) :=
  fun s _ => ⟨(),{s with FP87_Status := Runtime.setSlice s.FP87_Status j 1 v},
    ⟨rfl,rfl,.refl _,id⟩,fun _ => rfl⟩

theorem Total.fnstsw : Total (Instructions.Operations.FNSTSW false) := by
  unfold Instructions.Operations.FNSTSW FP87_Status.setC0 FP87_Status.setC1 FP87_Status.setC2
    FP87_Status.setC3
  repeat' first
  | (with_reducible refine Total.getThen _ (fun _ _ => ?_) (fun _ => ?_)); rfl
  | with_reducible refine Total.bind ?_ (fun _ => ?_)
  | with_reducible refine Total.ite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Total.pure _
  | with_reducible exact Total.fswBit _ _
  | with_reducible exact Total.unspecified 1 (by decide)
  | (exfalso; contradiction)

variable [inst : Bindings] {i : Fin 16} {s : BusCpu} {esc keep : Bool} {c : Instruction_Context}
  {ip : Addr} {x : BitVec 8} {n j : Nat} {op : Opcode i s esc c ip x n j keep}
  {t : BusCpu} {e : MemEffect}

theorem Stage.getStatus {K : BusCpu → Action Unit} (stage : Stage op t e (get >>= K))
    (same : ∀ X Y : BusCpu, X.FP87_Status = Y.FP87_Status → K X = K Y) : Stage op t e (K t) := by
  intro z v
  rw [stage z v]
  apply congrArg some
  change (K (assign (e.apply z) t)).run (assign (e.apply z) t) = _
  exact congrArg (fun m => m.run (assign (e.apply z) t)) (same (assign (e.apply z) t) t rfl)

theorem Stage.tryStore {A : Action (BitVec 16)} {H : Runtime.Error X86.Exception → Action Unit}
    {seg : Segment} {off addr target : Addr} {sv : BitVec 16}
    (d : DecoderState inst i s)
    (stage : Stage op t e (tryCatch (modify (fun st => {st with Next_IP := target}) >>= fun _ =>
      A >>= fun r => Logical_Mem_Write (size := 16) seg off r .Normal_Alignment false false
        .Memory_Type_Unknown false) H))
    (good : Good i s t e) (hA : Total A) (hs : UserAccess.SegmentOK seg off addr)
    (next : Canonical target)
    (hH : ∀ err Y, UserAccess.DataFault err →
      (H err).run Y = (.error err,{Y with FP87_Status := sv})) : PathReplay i s := by
  let t1 : BusCpu := {t with Next_IP := target}
  have en : Enabled (assign s t1) :=
    ⟨d.hardware.machine.cr0,d.hardware.machine.cr4,d.hardware.flat,d.hardware.machine.lma⟩
  obtain ⟨v,t2,p,run⟩ := hA _ en
  have g2 : Good i s t2 e := ⟨good.safe.trans p.flags,fun h => p.mxcsr (good.mx h),good.confined⟩
  have aeq (z : BusCpu) (vz : Prefix.Variant i s z) :
      A.run {assign (e.apply z) t with Next_IP := target} = (.ok v,assign (e.apply z) t2) := by
    obtain ⟨st,bb,es,_,rfl⟩ := vz
    have h2 := congrArg (fun w => overlay w (e.apply (perturb s st bb es))) p.regs
    exact (run _).trans (congrArg (Prod.mk _) h2.symm)
  have beq (z : BusCpu) (vz : Prefix.Variant i s z) :
      (modify (fun st => {st with Next_IP := target}) >>= fun _ =>
        A >>= fun r => Logical_Mem_Write (size := 16) seg off r .Normal_Alignment false false
          .Memory_Type_Unknown false).run (assign (e.apply z) t) =
      (Logical_Mem_Write (size := 16) seg off v .Normal_Alignment false false
          .Memory_Type_Unknown false).run (assign (e.apply z) t2) :=
    (specM_bind_run _ _ (s := assign (e.apply z) t)
      (t := {assign (e.apply z) t with Next_IP := target}) (value := ()) rfl).trans
      (specM_bind_run _ _ (aeq z vz))
  have acc := accessAt d g2
  rcases UserAccess.write acc.hardware acc.holes acc.backed hs (by unfold UserAccess.Width; omega) v
      .Normal_Alignment false false .Memory_Type_Unknown false with ⟨err,fault,wrun⟩ | ⟨ops,hc,wrun⟩
  · refine Stage.fault op (T := {afterFetches t2 1 with FP87_Status := sv}) d
      ⟨g2.safe,g2.mx,g2.confined⟩ (stops fault) ?_
    intro z vz
    rw [stage z vz,specM_tryCatch_run_error' _ _ ((beq z vz).trans
      (wrun _ (variantAt g2 vz))),hH _ _ fault]
    obtain ⟨_,_,_,_,rfl⟩ := vz
    rfl
  · have conf : UserAccess.Confined i (stored e ops).stores := fun q hq =>
      (List.mem_append.mp hq).elim (g2.confined q) (hc q)
    have stage' : Stage op (dataAccess t2 "store") (stored e ops) (pure ()) := by
      intro z vz
      rw [stage z vz,specM_tryCatch_run _ _ ((beq z vz).trans
        (wrun _ (variantAt g2 vz)))]
      obtain ⟨st,bb,es,_,rfl⟩ := vz
      have eq : UserAccess.afterStore (assign (e.apply (perturb s st bb es)) t2) ops =
          assign ((stored e ops).apply (perturb s st bb es)) (dataAccess t2 "store") := by
        first
          | (simp only [stored,MemEffect.apply,storeBytes_append]; done)
          | (simp only [stored,MemEffect.apply,storeBytes_append]; rfl)
          | (simp only [UserAccess.afterStore,stored,MemEffect.apply,storeBytes_append]; rfl)
      rw [eq]
      rfl
    exact Stage.finish d stage' ⟨g2.safe,g2.mx,conf⟩ (Uniform.pure ())
      (by show Canonical t2.Next_IP; rw [p.next]; exact next)

variable {ip : Addr} {c : Instruction_Context} {n j k : Nat} {b : BitVec 8}

set_option hygiene false in
local macro "dd_select" lemma:ident : tactic => `(tactic| (
  intro z v
  change (Decode_Legacy_0 ip c).run _ = _
  rw [decodeLegacy0_run_of_opcodeDD _ _ _ _ op.legacy.1.1.2.1 (op.read z v) (d.mode.after v j)]
  exact congrArg some ($lemma _ _ ip c b md reg (d.mode.after v k)
    (features d.hardware.machine.env _) (read z v))))

theorem ddFnstsw (read : ModByte i s ip j k b) (op : Opcode i s false c ip 0xdd n j keep)
    (d : DecoderState inst i s) (extra : OperandState s)
    (md : b.extractLsb' 6 2 ≠ 3#2) (reg : b.extractLsb' 3 3 = 7#3) : PathReplay i s := by
  have sel : Selected op k (Instructions.FNSTSW_MEMmem16 (BitVec.add ip 2#64) c
      (b.extractLsb' 6 2) (b.extractLsb' 0 3)) := by
    dd_select decodeLegacy0OpcodeDD_run_of_r7_memory
  unfold Instructions.FNSTSW_MEMmem16 at sel
  rcases Selected.addr sel d extra md with done | ⟨off0,seg,next,rip,rsp,off,l,can,hs,rel,sel⟩
  · exact done
  have sel := Selected.step sel off (fun X => liftM_run_of_ok rel X)
  rcases sel.task d with done | sel
  · exact done
  obtain ⟨a,hseg⟩ := hs off
  have stage := Stage.getStatus (Stage.start sel) (fun X Y h => by dsimp only; rw [h])
  refine Stage.tryStore (sv := (afterFetches s l).FP87_Status) d stage (Good.start i s l)
    Total.fnstsw hseg can ?_
  intro err Y fault
  obtain ⟨info,rfl,vec⟩ := fault
  dsimp only
  rcases vec with h|h|h|h <;>
    (simp only [h,beq_self_eq_true,Bool.true_or,Bool.or_true,pure_bind,↓reduceIte]; rfl)

end Kernel.Proofs.Direct.UserInstr.X87Odd
