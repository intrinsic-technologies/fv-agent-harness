import Harness.Spec.Channel.Harness.Workspace.Writes

set_option autoImplicit false
namespace JobChannel.Harness.Workspace
open Tools

def WriteArg (b : Bytes) (op : Op) : Prop :=
  ∃ rest n, op = .write 2 rest n ∧ rest <:+ b ∧ n ≤ count rest

def Replacement (p : Name) (m : Nat) (b : Bytes) (op : Op) : Prop :=
  op = .openFile 2 p replaceFlags m ∨ WriteArg b op ∨ op = .close 2

def Direct (a : Action) (op : Op) : Prop :=
  let p := work a.first
  match a.tool with
  | .listDir => op = .openFile 2 p {} 0 ∨ op = .listDir 2 ∨ op = .close 2
  | .readFile => op = .openFile 2 p {} 0 ∨ op = .read 2 8192 ∨ op = .close 2
  | .writeFile => Replacement p 420 a.value op
  | .stat => op = .stat p
  | .chmod => ∃ m, mode a.value = some m ∧ op = .chmod p m
  | .rename => ∃ dst, a.second = some dst ∧ op = .rename p (work dst)
  | .run => op = .fork 0 ∨ op = .exec compiler (argv a)

def Setup (f : File) (op : Op) : Prop :=
  (∃ p, [literal "work"] <+: p ∧ p <+: work f.path ∧ p.length < (work f.path).length ∧
    op = .mkdir p 493) ∨
  Replacement (work f.path) f.mode f.data op ∨ op = .chmod (work f.path) f.mode

private theorem write_arg {x : Attempt} {b : Bytes} {ns : List Nat}
    (h : x ∈ (writeFull b ns).1) : WriteArg b x.op := by
  induction ns generalizing b with
  | nil =>
    rw [writeFull] at h
    split at h
    · contradiction
    · cases List.mem_singleton.mp h
      exact ⟨_, 0, rfl, List.suffix_refl _, Nat.zero_le _⟩
  | cons n ns ih =>
    rw [writeFull] at h
    split at h
    · contradiction
    · split at h
      · rename_i ok
        rcases List.mem_cons.mp h with rfl | later
        · exact ⟨_, n, rfl, List.suffix_refl _, ok.2⟩
        · obtain ⟨rest, k, he, part, size⟩ := ih later
          exact ⟨rest, k, he, part.trans (List.drop_suffix n b), size⟩
      · cases List.mem_singleton.mp h
        exact ⟨_, 0, rfl, List.suffix_refl _, Nat.zero_le _⟩

private theorem replace_arg {x : Attempt} {p : Name} {m : Nat} {b : Bytes} {c : Choices}
    (h : x ∈ replace p m b c) : Replacement p m b x.op := by
  rcases List.mem_cons.mp h with rfl | later
  · exact .inl rfl
  split at later
  · rcases List.mem_append.mp later with w | close
    · exact .inr (.inl (write_arg w))
    · cases List.mem_singleton.mp close
      exact .inr (.inr rfl)
  · contradiction

private theorem browse_arg {x : Attempt} {p : Name} {what : Op} {c : Choices}
    (h : x ∈ browse p what c) :
    x.op = .openFile 2 p {} 0 ∨ x.op = what ∨ x.op = .close 2 := by
  rcases List.mem_cons.mp h with rfl | later
  · exact .inl rfl
  split at later
  · rcases List.mem_append.mp later with reads | close
    · rcases List.mem_append.mp reads with repeated | failed
      · cases (List.mem_replicate.mp repeated).2
        exact .inr (.inl rfl)
      · split at failed
        · contradiction
        · cases List.mem_singleton.mp failed
          exact .inr (.inl rfl)
    · cases List.mem_singleton.mp close
      exact .inr (.inr rfl)
  · contradiction

theorem direct_args {a : Action} {c : Choices} {x : Attempt} (h : x ∈ invoke a c) :
    Direct a x.op := by
  cases tool : a.tool <;> simp only [invoke, Direct, tool] at h ⊢
  · exact browse_arg h
  · exact browse_arg h
  · exact replace_arg h
  · cases List.mem_singleton.mp h
    rfl
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
    exact ⟨m, by simpa using hm, rfl⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    exact ⟨q, by simpa using hq, rfl⟩
  · split at h
    · rcases List.mem_cons.mp h with rfl | later
      · exact .inl rfl
      · split at later
        · cases List.mem_singleton.mp later
          exact .inr rfl
        · contradiction
    · contradiction

private theorem parent_arg {x : Attempt} {base parts : Name} (h : x ∈ parents base parts) :
    ∃ p, base <+: p ∧ p <+: base ++ parts ∧ p.length < (base ++ parts).length ∧
      x.op = .mkdir p 493 := by
  induction parts generalizing base with
  | nil => contradiction
  | cons a xs ih =>
    cases xs with
    | nil => contradiction
    | cons b bs =>
      rw [parents] at h
      rcases List.mem_cons.mp h with rfl | later
      · exact ⟨base ++ [a], List.prefix_append _ _, ⟨b :: bs, by simp⟩, by simp, rfl⟩
      · obtain ⟨p, start, part, len, eq⟩ := ih later
        exact ⟨p, (List.prefix_append _ _).trans start, by simpa using part,
          by simpa using len, eq⟩

theorem setup_args {f : File} {c : Choices} {x : Attempt} (h : x ∈ install f c) :
    Setup f x.op := by
  rcases List.mem_append.mp h with early | chmod
  · rcases List.mem_append.mp early with dir | file
    · exact .inl (parent_arg dir)
    · exact .inr (.inl (replace_arg file))
  · split at chmod
    · cases List.mem_singleton.mp chmod
      exact .inr (.inr rfl)
    · contradiction

end JobChannel.Harness.Workspace
