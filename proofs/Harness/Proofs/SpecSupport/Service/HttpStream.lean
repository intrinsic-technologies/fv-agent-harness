import Harness.Spec.Service.Http
import Harness.Proofs.FamilyChoice

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu

variable {s t : Input} {x : UInt8} {line : Bytes} {n : Nat}
  {m : Mode} {h : Fields} {xs ys zs part : Bytes} {bs ds : List Bytes}

def stream (s : Input) := s.pending ++ s.blocks.flatten

theorem take_stream (ok : Http.take s = some (x,t)) : stream s = x :: stream t := by
  obtain ⟨pending,blocks,k⟩ := s
  cases pending with
  | cons c cs =>
    simp only [Http.take,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨rfl,rfl⟩ := ok
    rfl
  | nil =>
    cases blocks with
    | nil => contradiction
    | cons b rest =>
      cases b with
      | nil => contradiction
      | cons c cs =>
        simp only [Http.take] at ok
        split at ok
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
          rfl
        · contradiction

theorem data_stream (ok : data n s = some (part,t)) : stream s = part ++ stream t := by
  induction n generalizing s part with
  | zero =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    rfl
  | succ n ih =>
    rw [data] at ok
    cases first : Http.take s with
    | none => rw [first] at ok; contradiction
    | some pair =>
      obtain ⟨c,u⟩ := pair
      rw [first] at ok
      cases rest : data n u with
      | none => simp [rest] at ok
      | some pair =>
        obtain ⟨bytes,v⟩ := pair
        simp only [rest,Option.map_some,Option.some.injEq,Prod.mk.injEq] at ok
        obtain ⟨rfl,rfl⟩ := ok
        rw [take_stream first,ih rest]
        rfl

theorem line_stream (ok : lineLoop n s = some (line,t)) : (stream t).Sublist (stream s) := by
  induction n generalizing line s with
  | zero => contradiction
  | succ n ih =>
    rw [lineLoop] at ok
    split at ok
    · contradiction
    cases first : Http.take {s with metadata := s.metadata+1} with
    | none => rw [first] at ok; contradiction
    | some pair =>
      obtain ⟨c,u⟩ := pair
      have eq : stream s = c :: stream u := take_stream (s := {s with metadata := s.metadata+1}) first
      rw [eq]
      apply List.Sublist.cons
      rw [first] at ok
      simp only at ok
      split at ok
      · split at ok
        · rename_i v lf
          have r := (Prod.mk.inj (Option.some.inj ok)).2
          subst v
          rw [take_stream lf]
          exact .cons _ (.refl _)
        · contradiction
      · split at ok
        · cases step : lineLoop n u with
          | none => simp [step] at ok
          | some pair =>
            obtain ⟨bytes,v⟩ := pair
            simp only [step,Option.map_some,Option.some.injEq,Prod.mk.injEq] at ok
            exact ih (ok.2 ▸ step)
        · contradiction

theorem headers_stream (ok : headers n h s = some (m,t)) : (stream t).Sublist (stream s) := by
  induction n generalizing h s with
  | zero => contradiction
  | succ n ih =>
    rw [headers] at ok
    split at ok
    · contradiction
    rename_i bytes u read
    have sub := line_stream (n := 8193) read
    split at ok
    · split at ok
      · cases val : h.framing with
        | none => simp [val] at ok
        | some w =>
          simp only [val,Option.map_some,Option.some.injEq,Prod.mk.injEq] at ok
          rw [← ok.2]; exact sub
      · contradiction
    · split at ok
      · contradiction
      split at ok
      · contradiction
      exact (ih ok).trans sub

theorem head_stream (ok : readHead ⟨[],bs,0⟩ = some (m,⟨ys,[],n⟩)) :
    ys.Sublist bs.flatten := by
  rw [readHead] at ok
  split at ok
  · contradiction
  rename_i bytes u read
  split at ok
  · simpa [stream] using (headers_stream ok).trans (line_stream (n := 8193) read)
  · contradiction

theorem stream_join (left : (part ++ ys).Sublist (xs ++ bs.flatten))
    (right : zs.Sublist (ys ++ ds.flatten)) :
    (part ++ zs).Sublist (xs ++ (bs ++ ds).flatten) := by
  rw [List.flatten_append,← List.append_assoc]
  have a := left.append_right ds.flatten
  rw [List.append_assoc] at a
  exact (right.append_left part).trans a

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
