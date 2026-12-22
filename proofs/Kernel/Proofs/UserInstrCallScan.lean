import Kernel.Proofs.UserInstrLive

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

namespace Prefix
variable {i : Fin 16} {s z : BusCpu}

private theorem callInitial (mode : Mode s) (v : Variant i s z) :
    Initial_Instruction_Context.run z =
      (.ok {legacyContext s.DS with address_size := 32, operand_size := 32},z) := by
  obtain ⟨st,m,es,_,rfl⟩ := v
  let t := perturb s st m es
  unfold Initial_Instruction_Context
  refine (specM_bind_run _ _ (show (get : Runtime.SpecM X86.Exception BusCpu BusCpu).run t =
      (.ok t,t) from rfl)).trans ?_
  refine (specM_bind_run _ _ (currentMode_run t mode.paging mode.lma)).trans ?_
  refine (specM_bind_run _ _ (in64BitMode_of_flatCode64 (s := t) mode.cs mode.lma)).trans ?_
  rfl

private theorem plainRex {x : Byte} (hx : ScanOpcode x) (t : BusCpu) :
    (do
      let b ← (Runtime.InitializedBits.read
        (Runtime.InitializedBits.ofValue (size := 8) x) : PM Byte)
      pure (BitVec.and b 240#8 == 64#8)).run t = some (.ok false,t) :=
  (partialSpecM_bind_run _ _ (initializedBitsRead_ofValue_run x t)).trans
    (congrArg (fun b => some (Except.ok b,t)) hx.1)

private theorem addZero (a : Addr) :
    (liftM (Std.Bits.Add_int (n := 64) a 0) : PM Addr).run z = some (.ok a,z) := by
  have h : BitVec.add a 0#64 = a := BitVec.add_zero a
  exact (show (liftM (Std.Bits.Add_int (n := 64) a 0) : PM Addr).run z =
    some (.ok (BitVec.add a 0#64),z) from rfl).trans (by rw [h])

variable [inst : Bindings]

theorem plainLegacy {x : Byte} (hx : ScanOpcode x) (mode : Mode s) (v : Variant i s z)
    (read : (Mem_Fetch s.RIP 8).run z = (.ok x,afterFetches z 1)) :
    (Decode_Legacy_Prefixes s.RIP).run z =
      some (.ok ({legacyContext s.DS with address_size := 32, operand_size := 32},
        x,0),afterFetches z 1) := by
  let ctx := {legacyContext s.DS with address_size := 32, operand_size := 32}
  unfold Decode_Legacy_Prefixes
  refine (partialSpecM_liftTotal_bind_run _ _ (callInitial mode v)).trans ?_
  refine (partialSpecM_bind_run (Runtime.PartialLoop.forIn _ ?body) _ (s := z)
    (t := afterFetches z 1)
    (value := (ctx,Runtime.InitializedBits.ofValue (size := 8) x,(0 : Int),false))
    ?loop).trans ?_
  case loop =>
    apply partialSpecM_loop_done_run
    refine (partialSpecM_bind_run _ _ (addZero s.RIP)).trans ?_
    refine (partialSpecM_liftTotal_bind_run _ _ read).trans ?_
    refine (partialSpecM_bind_run _ _ (plainRex hx _)).trans ?_
    simp only [HAnd.hAnd,AndOp.and,strictAnd,Bool.and_false,Bool.false_eq_true,↓reduceIte]
    refine (partialSpecM_bind_run _ _ (initializedBitsRead_ofValue_run x _)).trans ?_
    exact (partialSpecM_liftTotal_bind_run _ _
      (decodeLegacyPrefix_run_of_scanOpcode _ hx ctx _)).trans rfl
  exact (partialSpecM_bind_run _ _ (initializedBitsRead_ofValue_run x _)).trans rfl

theorem plainMap {x : Byte} {m : Instruction_Map} {ip : Addr} {n : Nat}
    (hx : ScanOpcode x) (mode : Mode s) (v : Variant i s z)
    (first : (Mem_Fetch s.RIP 8).run z = (.ok x,afterFetches z 1))
    (selected : (Decode_Legacy_Map s.RIP x).run (afterFetches z 1) =
      (.ok (m,ip),afterFetches z n)) :
    (Decode_Prefixes s.RIP).run z =
      some (.ok (legacyContext s.DS,m,ip,x),afterFetches z n) := by
  let ctx := {legacyContext s.DS with address_size := 32, operand_size := 32}
  unfold Decode_Prefixes
  refine (partialSpecM_bind_run _ _ (plainLegacy hx mode v first)).trans ?_
  refine (partialSpecM_liftTotal_bind_run _ _ (addressSize_scan ctx rfl _)).trans ?_
  refine (partialSpecM_bind_run _ _ (addZero s.RIP)).trans ?_
  refine (partialSpecM_liftTotal_bind_run _ _ (scanByte_noExtendedPrefix _ hx _ _)).trans ?_
  simp only [HAnd.hAnd,AndOp.and,strictAnd,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  refine (partialSpecM_liftTotal_bind_run _ _ (operandSize_scan (legacyContext s.DS)
    ⟨rfl,rfl,rfl,rfl,rfl⟩ _ (mode.after v 1))).trans ?_
  refine (partialSpecM_bind_run _ _ (addZero s.RIP)).trans ?_
  exact (partialSpecM_liftTotal_bind_run _ _ selected).trans rfl

theorem Bytes.answer (mem : Bytes i s) (n : Nat) (a : Addr) (b : Byte)
    (fit : (BitVec.add (BitVec.sub a s.RIP) 1#64).toNat ≤ 15)
    (ok : ((Mem_Fetch a 8).run (afterFetches s n)).1 = .ok b) (v : Variant i s z) :
    (Mem_Fetch a 8).run (afterFetches z n) = (.ok b,afterFetches z (n+1)) := by
  obtain ⟨r,_,run⟩ := mem n a fit
  have eq : r = .ok b := (congrArg Prod.fst (run s (.self i s))).symm.trans ok
  rw [run z v,eq]

omit inst in
theorem firstFits (s : BusCpu) :
    (BitVec.add (BitVec.sub s.RIP s.RIP) 1#64).toNat ≤ 15 := by
  rw [show BitVec.sub s.RIP s.RIP = 0#64 from BitVec.sub_self _]
  decide

theorem Bytes.start (mem : Bytes i s) {x : Byte}
    (first : ((Mem_Fetch s.RIP 8).run s).1 = .ok x) (v : Variant i s z) :
    (Mem_Fetch s.RIP 8).run z = (.ok x,afterFetches z 1) := by
  have read := mem.answer 0 s.RIP x (firstFits s) (by rw [afterFetches_zero]; exact first) v
  rw [afterFetches_zero] at read
  exact read

omit inst in
theorem plainContext (s : BusCpu) : Legacy s (legacyContext s.DS) :=
  ⟨⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,.inl rfl⟩,rfl,rfl⟩

end Prefix

variable [inst : Bindings] {i : Fin 16} {s : BusCpu}

private theorem callRuns (d : DecoderState inst i s)
    (first : ((Mem_Fetch s.RIP 8).run s).1 = .ok 0x0f)
    (second : ((Mem_Fetch (BitVec.add s.RIP 1#64) 8).run (afterFetches s 1)).1 = .ok 5) :
    Runs i s 2 (completeDecoded false
      (decoder true (BitVec.add s.RIP 1#64) (legacyContext s.DS))) := by
  intro z v
  have read := d.bytes.answer 1 _ 5 (fetch_offset_limit s.RIP 1 (by decide)) second v
  have selected := decodeLegacyMap_run_legacy1 s.RIP 5 _ _ read rfl rfl
  have scan := Prefix.plainMap scanOpcode_0F d.mode v (d.bytes.start first v) selected
  rw [← v.rip] at scan
  have run := fetch_legacy1 scan
  rw [v.rip] at run
  exact run

theorem DecoderState.callOpcode (d : DecoderState inst i s)
    (first : ((Mem_Fetch s.RIP 8).run s).1 = .ok 0x0f)
    (second : ((Mem_Fetch (BitVec.add s.RIP 1#64) 8).run (afterFetches s 1)).1 = .ok 5)
    (third : ((Mem_Fetch (BitVec.add s.RIP 1#64) 8).run (afterFetches s 2)).1 = .ok 5) :
    Opcode i s true (legacyContext s.DS) (BitVec.add s.RIP 1#64) 5 2 3 false := by
  refine ⟨Prefix.plainContext s,fun _ => rfl,fun bad => by contradiction,
    callRuns d first second,?_⟩
  intro z v
  exact d.bytes.answer 2 _ 5 (fetch_offset_limit s.RIP 1 (by decide)) third v

end Kernel.Proofs.Direct.UserInstr
