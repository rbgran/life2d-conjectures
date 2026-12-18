import AgarDensity.Tables4x4x2

namespace AgarDensity

def bs44_2 : ByteArray := buildReachChunk 2

theorem reach_chunk_2 : checkReachChunk 2 bs44_2 = true := by
  native_decide

theorem score_chunk_2 : checkScoreChunk 2 bs44_2 = true := by
  native_decide

end AgarDensity
