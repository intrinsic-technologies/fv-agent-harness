import Harness.Spec.Tools.WorkspaceRefinement
import Harness.Proofs.ToolsProvenance

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ToolsBinary
open _root_.JobChannel.Harness
open _root_.JobChannel.Harness.Workspace (Choices Scenario Attempt Request)
open _root_.JobChannel.Harness.Tools (Action)

theorem decode_encode_size (n : BitVec 32) : decodeBytes (encode_size n) = some n := by
  apply congrArg some
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [decode_size, octet, UInt8.toBitVec_ofBitVec, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases a : i < 8
  · simp [hi,a,show i < 16 by omega,show i < 24 by omega]
  by_cases b : i < 16
  · simp [hi,a,b,show i < 24 by omega,show i-8 < 8 by omega,
      show 8+(i-8) = i by omega] <;> omega
  by_cases c : i < 24
  · simp [hi,a,b,c,show ¬ i-8 < 8 by omega,show i-16 < 8 by omega,
      show 16+(i-16) = i by omega] <;> omega
  simp [hi,a,b,c,show ¬ i-8 < 8 by omega,show ¬ i-16 < 8 by omega,
    show i-24 < 8 by omega,show 24+(i-24) = i by omega] <;> omega

theorem encode_size_eq (n : BitVec 32) : encode_size n = le32 n.toNat := by
  simp only [encode_size,le32,List.cons.injEq,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> apply UInt8.toNat_inj.mp <;>
    simp only [octet,UInt8.toNat_ofBitVec,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow,Nat.toUInt8,UInt8.toNat_ofNat'] <;> omega

theorem decode_size_eq (a b c d : UInt8) :
    (decode_size a b c d).toNat = read32 a b c d := by
  have bound : read32 a b c d < 2^32 := by
    have := a.toNat_lt
    have := b.toNat_lt
    have := c.toNat_lt
    have := d.toNat_lt
    unfold read32
    omega
  have round := decode_encode_size (BitVec.ofNat 32 (read32 a b c d))
  rw [encode_size_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound,le32_read32,decodeBytes] at round
  rw [Option.some.inj round,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]

theorem header_exact {dir : Pipe} {f : Frame} (ok : f.ok dir) :
    header f = f.header ∧ (header f).length = CORE_HEADER := by
  have bound : f.body.length < 2^32 := fits_in_header ok
  rw [header,encode_size_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
  exact ⟨rfl,rfl⟩

theorem next_eq (raw : Bytes) : next raw = parse .command raw := by
  cases raw with
  | nil => rfl
  | cons t raw =>
    cases raw with
    | nil => rfl
    | cons a raw =>
      cases raw with
      | nil => rfl
      | cons b raw =>
        cases raw with
        | nil => rfl
        | cons c raw =>
          cases raw with
          | nil => rfl
          | cons d rest => rw [next,decode_size_eq]; rfl

theorem received_ok (fuel : Nat) (raw : Bytes) :
    ∀ f ∈ drain .command fuel raw, f.ok .command := by
  induction fuel generalizing raw with
  | zero => simp [drain]
  | succ fuel ih =>
    rw [drain]
    cases h : parse .command raw with
    | partialFrame | invalid => simp
    | got f tail => exact List.forall_mem_cons.mpr ⟨(parse_exact h).1, ih tail⟩

theorem tag_eq (t : UInt8) : tag t = Tool.fromTag t := by
  have all : ∀ i : Fin 256, tag (UInt8.ofBitVec (BitVec.ofFin i)) =
      Tool.fromTag (UInt8.ofBitVec (BitVec.ofFin i)) := by decide
  exact all t.toFin

theorem tag_bijection (t : UInt8) (tool : Tool) :
    tag t = some tool ↔ t = tool.tag := by
  rw [tag_eq]
  constructor
  · intro h
    unfold Tool.fromTag at h
    split at h <;> cases h <;> rfl
  · rintro rfl
    exact Tool.decode_tag _

theorem tool_args_eq (f : Frame) : tool_args f = Tools.prepare f := by
  rw [tool_args,tag_eq]
  rfl

private theorem scan_eq (p : Workspace.Name) (operation : Workspace.Op) (c : Choices) :
    scan p operation c = Workspace.browse p operation c := by
  cases h : c.opened <;> simp [h,scan,Workspace.browse]

private theorem write_content_eq (p : Workspace.Name) (b : Bytes) (c : Choices) :
    write_content p b c = Workspace.replace p 420 b c := by
  cases h : c.opened <;> simp [h,write_content,Workspace.replace,Workspace.replaceFlags]

theorem invoke_eq {f : Frame} {a : Action} (parsed : Tools.prepare f = some a) (c : Choices) :
    invoke f.tag a c = Workspace.invoke a c := by
  have hit := (Tools.prepare_safe parsed).tool
  rw [← tag_eq] at hit
  rw [(tag_bijection _ _).mp hit, invoke, Workspace.invoke]
  cases a.tool <;> first | rfl | exact scan_eq _ _ _ | exact write_content_eq _ _ _

theorem dispatch_eq (i : Nat) (f : Frame) (c : Choices) :
    dispatch i f c = Workspace.effects i f c := by
  rw [dispatch,tool_args_eq,Workspace.effects]
  cases h : Tools.prepare f with
  | none => rfl
  | some a =>
    have hit := (Tools.prepare_safe h).tool
    rw [← tag_eq] at hit
    dsimp only
    rw [invoke_eq h,(tag_bijection _ _).mp hit,Workspace.launched]
    cases a.tool <;> rfl

theorem result_eq (f : Frame) (c : Choices) : result f c = Workspace.reply f c := by
  rw [result,tool_args_eq,Workspace.reply]
  have ok : ¬ (c.output.length > CORE_RESULT_MAX ∨ text c.output = false) ↔
      c.output.length ≤ resultMax ∧ text c.output = true := by
    simp [resultMax,CORE_RESULT_MAX]
  split
  · rename_i h
    rw [ite_eq_right (fun yes => (ok.mpr yes) h)]
  · rename_i h
    rw [ite_eq_left (ok.mp h)]

theorem result_ok (f : Frame) (c : Choices) : (result f c).ok .result := by
  rw [result_eq,Workspace.reply]
  split
  · rename_i good
    split
    · exact decide_eq_true ⟨Or.inl rfl,good.1⟩
    · exact decide_eq_true ⟨Or.inr rfl,good.1⟩
  · unfold Frame.ok
    decide

theorem transmit_eq {f : Frame} (ok : f.ok .result) (rs : List Outcome) :
    transmit f rs = send f rs := by
  rw [transmit,(header_exact ok).1]
  rfl

theorem iteration_eq (i : Nat) (f : Frame) (c : Choices) :
    iteration i f c = Workspace.block i f c := by
  simp only [iteration,dispatch_eq,transmit_eq (result_ok f c),Workspace.block]
  rw [result_eq]

theorem execute_eq (s : Scenario) (i fuel : Nat) (raw : Bytes) :
    execute s i fuel raw = Workspace.loop s i (drain .command fuel raw) := by
  induction fuel generalizing i raw with
  | zero => rfl
  | succ fuel ih =>
    rw [execute,drain,next_eq]
    cases parse .command raw with
    | partialFrame | invalid => rfl
    | got f tail =>
      simp only [Workspace.loop,iteration_eq,transmit_eq (result_ok f (s.command i)),ih]
      rw [result_eq]

theorem main_eq (s : Scenario) (fuel : Nat) (raw : Bytes) :
    main s fuel raw = Workspace.program s (drain .command fuel raw) := by
  rw [main,execute_eq]
  rfl

end JobChannel.HTTPS.Agent.ToolsBinary
